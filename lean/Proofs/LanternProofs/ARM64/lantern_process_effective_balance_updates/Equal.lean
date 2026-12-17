import LanternProofs.ARM64.lantern_seen_size.TailOps
import LanternProofs.ARM64.lantern_store_size.Execution
import LanternReference.GetMaxPayloadGasLimit
import LanternProofs.ProcessEffectiveBalanceUpdates
import LanternModels.ARM64.lantern_process_effective_balance_updatesImage
import LanternProofs.ARM64.lantern_app_store_slot.Loop

namespace Lantern.Proofs.ARM64.lantern_process_effective_balance_updates

open Arm64 Lantern.Contract Lantern.Models Lantern.Models.ARM64
open Lantern.Reference Lantern.Reference.ProcessEffectiveBalanceUpdates
open Lantern.Proofs.ARM64.Contract Lantern.Proofs.ARM64.Helpers Lantern.Proofs.ARM64.Helpers.Mem
open Lantern.Proofs.ARM64.lantern_app_store_slot
  (r get put load movZ regOp retInst event loadStep movZStep immOp subResult cmpStep subC subZ addRegStep subRegStep retStep
    getPutSame getPutOther getNext getPc pcAt advancePcAt pcForward)

set_option linter.unusedSimpArgs false
set_option maxHeartbeats 1500000
set_option maxRecDepth 6144

private abbrev contract := spec

abbrev stepBound (_ : Lantern.Reference.Memory) (a : Args) := 35+41*a.count

def words (p : Shape) := match p with
  | .mainnetPre => lantern_process_effective_balance_updates.words0
  | .mainnetPost => lantern_process_effective_balance_updates.words1
  | .minimalPre => lantern_process_effective_balance_updates.words2
  | .minimalPost => lantern_process_effective_balance_updates.words3

def lengthOf (p : Shape) := if p.late then 72 else 63

private abbrev field (dst base : Nat) (off : BitVec 64) : Instr :=
  .ldr .W64 .X64 false (r dst) (.Offset (r base) off)

private abbrev publish (src : Reg) (base : Nat) (off : BitVec 64) : Instr :=
  .str .X64 src (.Offset (r base) off)
def opPreFork (p : Shape) : Nat → Instr
  | 0 => movZ 4 (valRef p % 65536)
  | 1 => .moveWide .W64 .MOVK (r 4) (BitVec.ofNat 16 (valRef p / 65536)) 16
  | 2 => regOp .ADD (r 4) (r 0) (r 4)
  | 3 => field 5 4 0
  | 4 => regOp .ADD (r 5) (r 0) (r 5)
  | 5 => field 6 4 16
  | 6 => regOp .ADD (r 6) (r 0) (r 6)
  | 7 => field 7 4 8
  | 8 => .moveWide .W64 .MOVZ (r 8) 45696 0
  | 9 => .moveWide .W64 .MOVK (r 8) 3814 16
  | 10 => .moveWide .W64 .MOVZ (r 9) 31872 0
  | 11 => .moveWide .W64 .MOVK (r 9) 19073 16
  | 12 => .moveWide .W64 .MOVZ (r 10) 51712 0
  | 13 => .moveWide .W64 .MOVK (r 10) 15258 16
  | 14 => .moveWide .W64 .MOVZ (r 11) 16384 0
  | 15 => .moveWide .W64 .MOVK (r 11) 29529 16
  | 16 => .moveWide .W64 .MOVK (r 11) 7 32
  | 17 => .logicalShift .W64 .ORR (r 13) .xzr (r 5) .LSL 0
  | 18 => .logicalShift .W64 .ORR (r 14) .xzr (r 6) .LSL 0
  | 19 => .logicalShift .W64 .ORR (r 15) .xzr (r 7) .LSL 0
  | 20 => .cbz .W64 false (r 15) 60
  | 21 => field 1 14 0
  | 22 => field 2 13 80
  | 23 => regOp .ADD (r 4) (r 1) (r 8)
  | 24 => regOp .SUBS .xzr (r 4) (r 1)
  | 25 => .bCond .CC 136
  | 26 => regOp .SUBS .xzr (r 4) (r 2)
  | 27 => .bCond .CC 16
  | 28 => regOp .ADD (r 4) (r 2) (r 9)
  | 29 => regOp .SUBS .xzr (r 4) (r 2)
  | 30 => .bCond .CC 116
  | 31 => immOp .ADD 13 13 128
  | 32 => immOp .ADD 14 14 8
  | 33 => immOp .SUB 15 15 1
  | 34 => .b (-56)
  | 35 => .cbz .W64 false (r 7) 80
  | 36 => field 1 6 0
  | 37 => field 2 5 80
  | 38 => regOp .ADD (r 4) (r 1) (r 8)
  | 39 => regOp .SUBS .xzr (r 4) (r 2)
  | 40 => .bCond .CC 16
  | 41 => regOp .ADD (r 4) (r 2) (r 9)
  | 42 => regOp .SUBS .xzr (r 4) (r 1)
  | 43 => .bCond .CS 32
  | 44 => .dataProc2 .W64 .UDIV (r 4) (r 1) (r 10)
  | 45 => .dataProc3 .W64 .MADD (r 4) (r 4) (r 10) .xzr
  | 46 => .logicalShift .W64 .ORR (r 2) .xzr (r 11) .LSL 0
  | 47 => regOp .SUBS .xzr (r 2) (r 4)
  | 48 => .bCond .CS 8
  | 49 => .logicalShift .W64 .ORR (r 4) .xzr (r 2) .LSL 0
  | 50 => publish (r 4) 5 80
  | 51 => immOp .ADD 5 5 128
  | 52 => immOp .ADD 6 6 8
  | 53 => immOp .SUB 7 7 1
  | 54 => .b (-76)
  | 55 => movZ 1 0
  | 56 => publish (r 1) 3 0
  | 57 => movZ 0 0
  | 58 => retInst
  | 59 => movZ 1 4
  | 60 => publish (r 1) 3 0
  | 61 => movZ 0 0
  | 62 => retInst
  | _ => retInst

def opPostFork (p : Shape) : Nat → Instr
  | 0 => movZ 4 (valRef p % 65536)
  | 1 => .moveWide .W64 .MOVK (r 4) (BitVec.ofNat 16 (valRef p / 65536)) 16
  | 2 => regOp .ADD (r 4) (r 0) (r 4)
  | 3 => field 5 4 0
  | 4 => regOp .ADD (r 5) (r 0) (r 5)
  | 5 => field 6 4 16
  | 6 => regOp .ADD (r 6) (r 0) (r 6)
  | 7 => field 7 4 8
  | 8 => .moveWide .W64 .MOVZ (r 8) 45696 0
  | 9 => .moveWide .W64 .MOVK (r 8) 3814 16
  | 10 => .moveWide .W64 .MOVZ (r 9) 31872 0
  | 11 => .moveWide .W64 .MOVK (r 9) 19073 16
  | 12 => .moveWide .W64 .MOVZ (r 10) 51712 0
  | 13 => .moveWide .W64 .MOVK (r 10) 15258 16
  | 14 => .moveWide .W64 .MOVZ (r 11) 16384 0
  | 15 => .moveWide .W64 .MOVK (r 11) 29529 16
  | 16 => .moveWide .W64 .MOVK (r 11) 7 32
  | 17 => .moveWide .W64 .MOVZ (r 12) 0 0
  | 18 => .moveWide .W64 .MOVK (r 12) 54864 16
  | 19 => .moveWide .W64 .MOVK (r 12) 476 32
  | 20 => .logicalShift .W64 .ORR (r 13) .xzr (r 5) .LSL 0
  | 21 => .logicalShift .W64 .ORR (r 14) .xzr (r 6) .LSL 0
  | 22 => .logicalShift .W64 .ORR (r 15) .xzr (r 7) .LSL 0
  | 23 => .cbz .W64 false (r 15) 60
  | 24 => field 1 14 0
  | 25 => field 2 13 80
  | 26 => regOp .ADD (r 4) (r 1) (r 8)
  | 27 => regOp .SUBS .xzr (r 4) (r 1)
  | 28 => .bCond .CC 160
  | 29 => regOp .SUBS .xzr (r 4) (r 2)
  | 30 => .bCond .CC 16
  | 31 => regOp .ADD (r 4) (r 2) (r 9)
  | 32 => regOp .SUBS .xzr (r 4) (r 2)
  | 33 => .bCond .CC 140
  | 34 => immOp .ADD 13 13 128
  | 35 => immOp .ADD 14 14 8
  | 36 => immOp .SUB 15 15 1
  | 37 => .b (-56)
  | 38 => .cbz .W64 false (r 7) 104
  | 39 => field 1 6 0
  | 40 => field 2 5 80
  | 41 => regOp .ADD (r 4) (r 1) (r 8)
  | 42 => regOp .SUBS .xzr (r 4) (r 2)
  | 43 => .bCond .CC 16
  | 44 => regOp .ADD (r 4) (r 2) (r 9)
  | 45 => regOp .SUBS .xzr (r 4) (r 1)
  | 46 => .bCond .CS 56
  | 47 => .dataProc2 .W64 .UDIV (r 4) (r 1) (r 10)
  | 48 => .dataProc3 .W64 .MADD (r 4) (r 4) (r 10) .xzr
  | 49 => .logicalShift .W64 .ORR (r 2) .xzr (r 11) .LSL 0
  | 50 => field 1 5 48
  | 51 => .logicalImm .W64 .AND (r 1) (r 1) 255
  | 52 => movZ 13 2
  | 53 => regOp .SUBS .xzr (r 1) (r 13)
  | 54 => .bCond .NE 8
  | 55 => .logicalShift .W64 .ORR (r 2) .xzr (r 12) .LSL 0
  | 56 => regOp .SUBS .xzr (r 2) (r 4)
  | 57 => .bCond .CS 8
  | 58 => .logicalShift .W64 .ORR (r 4) .xzr (r 2) .LSL 0
  | 59 => publish (r 4) 5 80
  | 60 => immOp .ADD 5 5 128
  | 61 => immOp .ADD 6 6 8
  | 62 => immOp .SUB 7 7 1
  | 63 => .b (-100)
  | 64 => movZ 1 0
  | 65 => publish (r 1) 3 0
  | 66 => movZ 0 0
  | 67 => retInst
  | 68 => movZ 1 4
  | 69 => publish (r 1) 3 0
  | 70 => movZ 0 0
  | 71 => retInst
  | _ => retInst

def instruction (p : Shape) (k : Nat) := if p.late then opPostFork p k else opPreFork p k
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

private theorem condNE (x y : BitVec 64) :
    ConditionHolds .NE (AddWithCarry64 x (~~~y) true).2 = decide (x ≠ y) := by
  simp only [ConditionHolds,subZ]
  apply Bool.eq_iff_iff.mpr
  simp only [Bool.not_eq_true',decide_eq_true_eq,beq_eq_false_iff_ne]
  bv_omega


private theorem overflow (x d : Nat) (hx : x < 2^64) (hd : 0 < d) (hu : d < 2^64) :
    (addr (x+d)).toNat < (addr x).toNat ↔ ¬x+d < 2^64 := by
  rw [BitVec.toNat_ofNat,BitVec.toNat_ofNat,Nat.mod_eq_of_lt hx]
  by_cases h : x+d < 2^64
  · rw [Nat.mod_eq_of_lt h];omega
  · rw [Nat.mod_eq_sub_mod (by omega),Nat.mod_eq_of_lt (by omega)];omega

namespace PreFork
private theorem finish57 {e : Env} {a : Args} {m : Lantern.Reference.Memory}
    (hg : ¬(shape a).late = true) (ha : admitted e m a) (b : State) (h : Ready e a 57 b)
    (ok : Post m a 0 b.mem.read8) : Runs e m a b [quiet e 57, quiet e 58] := by
  have pc := h.pc
  have loaded : e.prog.CodeLoaded b.mem := h.mem.loaded
  let d := (put b 0 0).advancePC
  let f := d.setPC (ret e)
  have pd : d.pc = pcAt e 58 := advancePcAt (s := put b 0 0) pc
  have saved (k : Nat) (lo : 18 ≤ k) (up : k ≤ 30) : get d k = get e.state k := by
    have same : get b k = get b k := rfl
    simp only [d,getNext,getPutOther _ _ _ _ (apartReg lo up (by decide : 0 < 18)),same]
    exact h.saved k lo up
  have last : e.prog.evalInst retInst d = f := by
    rw [retStep,saved 30 (by decide) (by decide)]
    rfl
  have fetched := fetch (s := d) (i := ⟨58,by unfold lengthOf;rw [ite_eq_right hg];decide⟩) ha.1 loaded pd
  rw [show instruction (shape a) 58 = retInst by unfold instruction;rw [ite_eq_right hg];rfl] at fetched
  have done := DWalk.last (s := d) (prog := e.prog) (mkEv := e.mkEvent) h.running
    fetched (by rfl) (by rw [last]; exact h.running)
  have obs : e.mkEvent retInst d = quiet e 58 := by
    rw [ha.1.mkEvent]
    exact Event.mk.injEq .. |>.mpr ⟨pd,h.sp,rfl,rfl⟩
  rw [last,obs] at done

  have third : Fragment e b d (quiet e 57) :=
    single ha.1 loaded h.running pc (by unfold lengthOf;rw [ite_eq_right hg];decide) (movZ 0 0)
      (by unfold instruction;rw [ite_eq_right hg];rfl) rfl rfl
      (movZStep e.prog b 0 0) (Event.mk.injEq .. |>.mpr ⟨pc,h.sp,rfl,rfl⟩)
  refine ⟨f,third _ _ done,⟨⟨⟨rfl,h.sp,?_,?_⟩,h.fp⟩,h.running,?_,?_⟩,?_⟩
  · intro j lo up
    exact saved j (by omega) (by omega)
  · exact saved 18 (by decide) (by decide)
  · exact h.mem.perm
  · exact h.mem.lazyOk
  · simp only [f,d,getPc,getNext,getPutSame _ 0 _ (by decide)]
    exact ok

private theorem finish61 {e : Env} {a : Args} {m : Lantern.Reference.Memory}
    (hg : ¬(shape a).late = true) (ha : admitted e m a) (b : State) (h : Ready e a 61 b)
    (ok : Post m a 0 b.mem.read8) : Runs e m a b [quiet e 61, quiet e 62] := by
  have pc := h.pc
  have loaded : e.prog.CodeLoaded b.mem := h.mem.loaded
  let d := (put b 0 0).advancePC
  let f := d.setPC (ret e)
  have pd : d.pc = pcAt e 62 := advancePcAt (s := put b 0 0) pc
  have saved (k : Nat) (lo : 18 ≤ k) (up : k ≤ 30) : get d k = get e.state k := by
    have same : get b k = get b k := rfl
    simp only [d,getNext,getPutOther _ _ _ _ (apartReg lo up (by decide : 0 < 18)),same]
    exact h.saved k lo up
  have last : e.prog.evalInst retInst d = f := by
    rw [retStep,saved 30 (by decide) (by decide)]
    rfl
  have fetched := fetch (s := d) (i := ⟨62,by unfold lengthOf;rw [ite_eq_right hg];decide⟩) ha.1 loaded pd
  rw [show instruction (shape a) 62 = retInst by unfold instruction;rw [ite_eq_right hg];rfl] at fetched
  have done := DWalk.last (s := d) (prog := e.prog) (mkEv := e.mkEvent) h.running
    fetched (by rfl) (by rw [last]; exact h.running)
  have obs : e.mkEvent retInst d = quiet e 62 := by
    rw [ha.1.mkEvent]
    exact Event.mk.injEq .. |>.mpr ⟨pd,h.sp,rfl,rfl⟩
  rw [last,obs] at done

  have third : Fragment e b d (quiet e 61) :=
    single ha.1 loaded h.running pc (by unfold lengthOf;rw [ite_eq_right hg];decide) (movZ 0 0)
      (by unfold instruction;rw [ite_eq_right hg];rfl) rfl rfl
      (movZStep e.prog b 0 0) (Event.mk.injEq .. |>.mpr ⟨pc,h.sp,rfl,rfl⟩)
  refine ⟨f,third _ _ done,⟨⟨⟨rfl,h.sp,?_,?_⟩,h.fp⟩,h.running,?_,?_⟩,?_⟩
  · intro j lo up
    exact saved j (by omega) (by omega)
  · exact saved 18 (by decide) (by decide)
  · exact h.mem.perm
  · exact h.mem.lazyOk
  · simp only [f,d,getPc,getNext,getPutSame _ 0 _ (by decide)]
    exact ok

def stop (e : Env) (a : Args) := quiet e 59 :: writeLog e 60 (a.out) :: quiet e 61 :: quiet e 62 :: []
def success (e : Env) (a : Args) := quiet e 55 :: writeLog e 56 (a.out) :: quiet e 57 :: quiet e 58 :: []
def writeBack (e : Env) (a : Args) (i : Nat) (tail : List Event) :=
  quiet e 47 :: quiet e 48 ::
  if cap a i < a.bal i - a.bal i % 1000000000 then quiet e 49 :: writeLog e 50 (cell a i) :: tail
  else writeLog e 50 (cell a i) :: tail
def changeLog (e : Env) (a : Args) (i : Nat) (tail : List Event) :=
  quiet e 44 :: quiet e 45 :: quiet e 46 ::
  writeBack e a i tail
def payLog (e : Env) (a : Args) (i : Nat) : Nat → List Event
  | 0 => quiet e 35 :: success e a
  | n+1 =>
    let tail := quiet e 51 :: quiet e 52 :: quiet e 53 :: quiet e 54 :: payLog e a (i+1) n
    quiet e 35 :: readLog e 36 (funds a i) :: readLog e 37 (cell a i) :: quiet e 38 :: quiet e 39 :: quiet e 40 ::
      if a.bal i + 250000000 < a.eff i then changeLog e a i tail
      else quiet e 41 :: quiet e 42 :: quiet e 43 ::
        if a.eff i + 1250000000 < a.bal i then changeLog e a i tail else tail
def checkLog (e : Env) (a : Args) (i : Nat) : Nat → List Event
  | 0 => quiet e 20 :: payLog e a 0 a.count
  | n+1 =>
    let tail := quiet e 31 :: quiet e 32 :: quiet e 33 :: quiet e 34 :: checkLog e a (i+1) n
    quiet e 20 :: readLog e 21 (funds a i) :: readLog e 22 (cell a i) :: quiet e 23 :: quiet e 24 :: quiet e 25 ::
      if a.bal i + 250000000 < 2^64 then
        if a.bal i + 250000000 < a.eff i then quiet e 26 :: quiet e 27 :: tail
        else quiet e 26 :: quiet e 27 :: quiet e 28 :: quiet e 29 :: quiet e 30 :: if a.eff i + 1250000000 < 2^64 then tail else stop e a
      else stop e a
def trace (e : Env) (a : Args) := quiet e 0 :: quiet e 1 :: quiet e 2 :: readLog e 3 (headAt a) :: quiet e 4 :: readLog e 5 (headAt a+16) :: quiet e 6 :: readLog e 7 (headAt a+8) :: quiet e 8 :: quiet e 9 :: quiet e 10 :: quiet e 11 :: quiet e 12 :: quiet e 13 :: quiet e 14 :: quiet e 15 :: quiet e 16 :: quiet e 17 :: quiet e 18 :: quiet e 19 :: checkLog e a 0 a.count

theorem safeTrace (e : Env) (m : Lantern.Reference.Memory) (a : Args) (he : Entry m a) :
    Safe e a (trace e a) (stepBound m a) := by
  have nil : Safe e a [] 0 := ⟨by simp,rfl,by simp,by simp⟩
  have hb := he.bounds
  have c0 : cursor a 0 ≤ cursor a a.count := by unfold cursor;omega
  have f0 : funds a 0 ≤ funds a a.count := by unfold funds;omega
  have done : Safe e a (success e a) 4 := ((((nil.skip 58).skip 57).io 56 true (a.out) 8 (fun j hj => (by left;rw [← BitVec.ofNat_add];unfold Within;rw [BitVec.toNat_ofNat,Nat.mod_eq_of_lt (by omega)];omega))).skip 55)
  have err : Safe e a (stop e a) 4 := ((((nil.skip 62).skip 61).io 60 true (a.out) 8 (fun j hj => (by left;rw [← BitVec.ofNat_add];unfold Within;rw [BitVec.toNat_ofNat,Nat.mod_eq_of_lt (by omega)];omega))).skip 59)
  have calcSafe (i : Nat) (hi : i < a.count) (tail : List Event) (k : Nat) (h : Safe e a tail k) :
      Safe e a (changeLog e a i tail) (k+13) := by
    have hr := he.row hi
    have st := (h.io 50 true (cell a i) 8 (fun j hj => (by right;refine ⟨i,hi,?_⟩;rw [← BitVec.ofNat_add];unfold Within cell;rw [BitVec.toNat_ofNat,Nat.mod_eq_of_lt (by omega)];omega)))
    have wr : Safe e a (writeBack e a i tail) (k+4) := by
      unfold writeBack
      split
      · exact (((st.skip 49).skip 48).skip 47)
      · exact ((st.skip 48).skip 47).raise (by omega)
    unfold changeLog
    exact (((wr.skip 46).skip 45).skip 44).raise (by omega)
  have pay (n i : Nat) (ct : i+n = a.count) : Safe e a (payLog e a i n) (5+26*n) := by
    induction n generalizing i with
    | zero => exact done.skip 35
    | succ n ih =>
      have hi : i < a.count := by omega
      have hr := he.row hi
      have tail := (((((ih (i+1) (by omega)).skip 54).skip 53).skip 52).skip 51)
      have step := calcSafe i hi _ _ tail
      rw [payLog]
      split
      · exact ((((((step.skip 40).skip 39).skip 38).io 37 false (cell a i) 8 (fun j hj => (by change Readable a _;rw [← BitVec.ofNat_add];unfold Readable Within;unfold cell;rw [BitVec.toNat_ofNat,Nat.mod_eq_of_lt (by omega)];omega))).io 36 false (funds a i) 8 (fun j hj => (by change Readable a _;rw [← BitVec.ofNat_add];unfold Readable Within;rw [BitVec.toNat_ofNat,Nat.mod_eq_of_lt (by omega)];omega))).skip 35).raise (by omega)
      · split
        · exact (((((((((step.skip 43).skip 42).skip 41).skip 40).skip 39).skip 38).io 37 false (cell a i) 8 (fun j hj => (by change Readable a _;rw [← BitVec.ofNat_add];unfold Readable Within;unfold cell;rw [BitVec.toNat_ofNat,Nat.mod_eq_of_lt (by omega)];omega))).io 36 false (funds a i) 8 (fun j hj => (by change Readable a _;rw [← BitVec.ofNat_add];unfold Readable Within;rw [BitVec.toNat_ofNat,Nat.mod_eq_of_lt (by omega)];omega))).skip 35).raise (by omega)
        · exact (((((((((tail.skip 43).skip 42).skip 41).skip 40).skip 39).skip 38).io 37 false (cell a i) 8 (fun j hj => (by change Readable a _;rw [← BitVec.ofNat_add];unfold Readable Within;unfold cell;rw [BitVec.toNat_ofNat,Nat.mod_eq_of_lt (by omega)];omega))).io 36 false (funds a i) 8 (fun j hj => (by change Readable a _;rw [← BitVec.ofNat_add];unfold Readable Within;rw [BitVec.toNat_ofNat,Nat.mod_eq_of_lt (by omega)];omega))).skip 35).raise (by omega)
  have check (n i : Nat) (ct : i+n = a.count) :
      Safe e a (checkLog e a i n) (6+26*a.count+15*n) := by
    induction n generalizing i with
    | zero => exact ((pay a.count 0 (by omega)).skip 20).raise (by omega)
    | succ n ih =>
      have hi : i < a.count := by omega
      have hr := he.row hi
      have tail := (((((ih (i+1) (by omega)).skip 34).skip 33).skip 32).skip 31)
      rw [checkLog]
      split
      · split
        · exact ((((((((tail.skip 27).skip 26).skip 25).skip 24).skip 23).io 22 false (cell a i) 8 (fun j hj => (by change Readable a _;rw [← BitVec.ofNat_add];unfold Readable Within;unfold cell;rw [BitVec.toNat_ofNat,Nat.mod_eq_of_lt (by omega)];omega))).io 21 false (funds a i) 8 (fun j hj => (by change Readable a _;rw [← BitVec.ofNat_add];unfold Readable Within;rw [BitVec.toNat_ofNat,Nat.mod_eq_of_lt (by omega)];omega))).skip 20).raise (by omega)
        · split
          · exact (((((((((((tail.skip 30).skip 29).skip 28).skip 27).skip 26).skip 25).skip 24).skip 23).io 22 false (cell a i) 8 (fun j hj => (by change Readable a _;rw [← BitVec.ofNat_add];unfold Readable Within;unfold cell;rw [BitVec.toNat_ofNat,Nat.mod_eq_of_lt (by omega)];omega))).io 21 false (funds a i) 8 (fun j hj => (by change Readable a _;rw [← BitVec.ofNat_add];unfold Readable Within;rw [BitVec.toNat_ofNat,Nat.mod_eq_of_lt (by omega)];omega))).skip 20).raise (by omega)
          · exact (((((((((((err.skip 30).skip 29).skip 28).skip 27).skip 26).skip 25).skip 24).skip 23).io 22 false (cell a i) 8 (fun j hj => (by change Readable a _;rw [← BitVec.ofNat_add];unfold Readable Within;unfold cell;rw [BitVec.toNat_ofNat,Nat.mod_eq_of_lt (by omega)];omega))).io 21 false (funds a i) 8 (fun j hj => (by change Readable a _;rw [← BitVec.ofNat_add];unfold Readable Within;rw [BitVec.toNat_ofNat,Nat.mod_eq_of_lt (by omega)];omega))).skip 20).raise (by omega)
      · exact ((((((err.skip 25).skip 24).skip 23).io 22 false (cell a i) 8 (fun j hj => (by change Readable a _;rw [← BitVec.ofNat_add];unfold Readable Within;unfold cell;rw [BitVec.toNat_ofNat,Nat.mod_eq_of_lt (by omega)];omega))).io 21 false (funds a i) 8 (fun j hj => (by change Readable a _;rw [← BitVec.ofNat_add];unfold Readable Within;rw [BitVec.toNat_ofNat,Nat.mod_eq_of_lt (by omega)];omega))).skip 20).raise (by omega)
  have path := check a.count 0 (by omega)
  unfold stepBound trace
  exact ((((((((((((((((((((path.skip 19).skip 18).skip 17).skip 16).skip 15).skip 14).skip 13).skip 12).skip 11).skip 10).skip 9).skip 8).io 7 false (headAt a+8) 8 (fun j hj => (by change Readable a _;rw [← BitVec.ofNat_add];unfold Readable Within;rw [BitVec.toNat_ofNat,Nat.mod_eq_of_lt (by omega)];omega))).skip 6).io 5 false (headAt a+16) 8 (fun j hj => (by change Readable a _;rw [← BitVec.ofNat_add];unfold Readable Within;rw [BitVec.toNat_ofNat,Nat.mod_eq_of_lt (by omega)];omega))).skip 4).io 3 false (headAt a) 8 (fun j hj => (by change Readable a _;rw [← BitVec.ofNat_add];unfold Readable Within;rw [BitVec.toNat_ofNat,Nat.mod_eq_of_lt (by omega)];omega))).skip 2).skip 1).skip 0).raise (by omega)

theorem same {e₁ e₂ : Env} (hp : SamePublic e₁ e₂) (a : Args) : trace e₁ a = trace e₂ a := by
  have p (n i : Nat) : payLog e₁ a i n = payLog e₂ a i n := by
    induction n generalizing i with
    | zero => simp only [payLog,success,quiet,writeLog,pcAt,hp.1,hp.2.2.2.2.2.1]
    | succ n ih =>
      rw [payLog,payLog,ih]
      simp only [changeLog,writeBack,quiet,readLog,writeLog,pcAt,hp.1,hp.2.2.2.2.2.1]
  have chk (n i : Nat) : checkLog e₁ a i n = checkLog e₂ a i n := by
    induction n generalizing i with
    | zero => simp only [checkLog,p,quiet,pcAt,hp.1,hp.2.2.2.2.2.1]
    | succ n ih =>
      rw [checkLog,checkLog,ih]
      simp only [stop,quiet,readLog,writeLog,pcAt,hp.1,hp.2.2.2.2.2.1]
  simp only [trace,chk,quiet,readLog,pcAt,hp.1,hp.2.2.2.2.2.1]

private structure Paying (m : Lantern.Reference.Memory) (a : Args) (i n : Nat) (s : State) : Prop where
  paid : Applied m a i s.mem.read8
  x3 : get s 3 = addr (a.out)
  x5 : get s 5 = addr (cursor a i)
  x6 : get s 6 = addr (funds a i)
  x7 : get s 7 = addr (n)
  x8 : get s 8 = addr (250000000)
  x9 : get s 9 = addr (1250000000)
  x10 : get s 10 = addr (1000000000)
  x11 : get s 11 = addr (32000000000)
private structure Checking (m : Lantern.Reference.Memory) (a : Args) (i n : Nat) (s : State) : Prop where
  mem : s.mem.read8 = m
  x3 : get s 3 = addr (a.out)
  x5 : get s 5 = addr (cursor a 0)
  x6 : get s 6 = addr (funds a 0)
  x7 : get s 7 = addr (a.count)
  x8 : get s 8 = addr (250000000)
  x9 : get s 9 = addr (1250000000)
  x10 : get s 10 = addr (1000000000)
  x11 : get s 11 = addr (32000000000)
  x13 : get s 13 = addr (cursor a i)
  x14 : get s 14 = addr (funds a i)
  x15 : get s 15 = addr (n)

private theorem endsuccess {e : Env} {a : Args} {m : Lantern.Reference.Memory}
    (hg : ¬(shape a).late = true) (he : Entry m a) (ha : admitted e m a) (s55 : State)
    (H55 : Ready e a 55 s55) (dst : get s55 3 = addr a.out) (ok : allValid a) (h : Applied m a a.count s55.mem.read8) :
    Runs e m a s55 (success e a) := by
  let s56 := (put s55 1 (0)).advancePC
  obtain ⟨step55,H56⟩ := logicalStep ha (s := s55) H55 1 (0)
    (by decide) (by unfold lengthOf;rw [ite_eq_right hg];decide) (movZ 1 0) (by unfold instruction;rw [ite_eq_right hg];rfl) (movZStep e.prog s55 1 0)
    (Event.mk.injEq .. |>.mpr ⟨H55.pc,H55.sp,rfl,rfl⟩) rfl rfl
  obtain ⟨s57,step56,H57,wr,_⟩ := storeNext ha H56 (r 1) 3 0 a.out 0 (by unfold lengthOf;rw [ite_eq_right hg];decide) (by unfold instruction;rw [ite_eq_right hg];rfl)
    (by change get s55 3 + addr 0 = _;rw [dst,← BitVec.ofNat_add,Nat.add_zero]) rfl (by decide) he.outFit (fun _ w => .inl w)
  have rest := finish57 hg ha _ H57 (h.finish he ok wr)
  obtain ⟨f,walk,post⟩ := rest
  exact ⟨f,step55 _ _ (step56 _ _ (walk)),post⟩

private theorem endstop {e : Env} {a : Args} {m : Lantern.Reference.Memory}
    (hg : ¬(shape a).late = true) (he : Entry m a) (ha : admitted e m a) (s59 : State)
    (H59 : Ready e a 59 s59) (dst : get s59 3 = addr a.out) (no : ¬allValid a) (mem : s59.mem.read8 = m) :
    Runs e m a s59 (stop e a) := by
  let s60 := (put s59 1 (4)).advancePC
  obtain ⟨step59,H60⟩ := logicalStep ha (s := s59) H59 1 (4)
    (by decide) (by unfold lengthOf;rw [ite_eq_right hg];decide) (movZ 1 4) (by unfold instruction;rw [ite_eq_right hg];rfl) (movZStep e.prog s59 1 4)
    (Event.mk.injEq .. |>.mpr ⟨H59.pc,H59.sp,rfl,rfl⟩) rfl rfl
  obtain ⟨s61,step60,H61,wr,_⟩ := storeNext ha H60 (r 1) 3 0 a.out 4 (by unfold lengthOf;rw [ite_eq_right hg];decide) (by unfold instruction;rw [ite_eq_right hg];rfl)
    (by change get s59 3 + addr 0 = _;rw [dst,← BitVec.ofNat_add,Nat.add_zero]) rfl (by decide) he.outFit (fun _ w => .inl w)
  have h : s60.mem.read8 = m := mem
  rw [h] at wr
  unfold allValid validThrough at no
  obtain ⟨i,bad⟩ := Classical.not_forall.mp no
  have hi : i < a.count := Classical.byContradiction (fun n => bad (fun h => False.elim (n h)))
  have ok := finishError hi (fun hs => bad (fun _ => hs)) wr
  have rest := finish61 hg ha _ H61 ok
  obtain ⟨f,walk,post⟩ := rest
  exact ⟨f,step59 _ _ (step60 _ _ (walk)),post⟩

private theorem advanceCheck {e : Env} {a : Args} {m : Lantern.Reference.Memory}
    (hg : ¬(shape a).late = true) (he : Entry m a) (ha : admitted e m a)
    {i n : Nat} (count : i+(n+1) = a.count)
    (s31 : State) (H31 : Ready e a 31 s31) (u : Checking m a i (n+1) s31)
    (ok : safe (a.bal i) (a.eff i)) (past : validThrough a i) (cont : validThrough a (i+1) → ∀ s, Ready e a 20 s → Checking m a (i+1) n s → Runs e m a s (checkLog e a (i+1) n)) :
    Runs e m a s31 ((quiet e 31 :: quiet e 32 :: quiet e 33 :: quiet e 34 :: checkLog e a (i+1) n)) := by
  have hi : i < a.count := by omega
  have hb := he.bounds
  have hr := he.row hi
  let s32 := (put s31 13 (addr (cursor a (i+1)))).advancePC
  obtain ⟨step31,H32⟩ := logicalStep ha (s := s31) H31 13 (addr (cursor a (i+1)))
    (by decide) (by unfold lengthOf;rw [ite_eq_right hg];decide) (immOp .ADD 13 13 128) (by unfold instruction;rw [ite_eq_right hg];rfl) (by
      change (put s31 13 (AddWithCarry64 (get s31 13) 128 false).1).advancePC = _
      rw [addWithCarry64_false_res,show get s31 13 = addr (cursor a i) from u.x13,
        show cursor a (i+1) = cursor a i+128 by unfold cursor;omega]
      unfold addr;rw [BitVec.ofNat_add];rfl)
    (Event.mk.injEq .. |>.mpr ⟨H31.pc,H31.sp,rfl,rfl⟩) rfl rfl
  let s33 := (put s32 14 (addr (funds a (i+1)))).advancePC
  obtain ⟨step32,H33⟩ := logicalStep ha (s := s32) H32 14 (addr (funds a (i+1)))
    (by decide) (by unfold lengthOf;rw [ite_eq_right hg];decide) (immOp .ADD 14 14 8) (by unfold instruction;rw [ite_eq_right hg];rfl) (by
      change (put s32 14 (AddWithCarry64 (get s32 14) 8 false).1).advancePC = _
      rw [addWithCarry64_false_res,show get s32 14 = addr (funds a i) from u.x14,
        show funds a (i+1) = funds a i+8 by unfold funds;omega]
      unfold addr;rw [BitVec.ofNat_add];rfl)
    (Event.mk.injEq .. |>.mpr ⟨H32.pc,H32.sp,rfl,rfl⟩) rfl rfl
  let s34 := (put s33 15 (addr n)).advancePC
  obtain ⟨step33,H34⟩ := logicalStep ha (s := s33) H33 15 (addr n)
    (by decide) (by unfold lengthOf;rw [ite_eq_right hg];decide) (immOp .SUB 15 15 1) (by unfold instruction;rw [ite_eq_right hg];rfl) (by
      change (put s33 15 (AddWithCarry64 (get s33 15) (~~~1) true).1).advancePC = _
      rw [subResult,show get s33 15 = addr (n+1) from u.x15];unfold addr;rw [BitVec.ofNat_add];simp [BitVec.add_sub_cancel])
    (Event.mk.injEq .. |>.mpr ⟨H33.pc,H33.sp,rfl,rfl⟩) rfl rfl
  have step34 : Fragment e s34 (s34.setPC (s34.pc+(-56))) (quiet e 34) :=
    single ha.1 H34.mem.loaded H34.running H34.pc (by unfold lengthOf;rw [ite_eq_right hg];decide)
      (.b (-56)) (by unfold instruction;rw [ite_eq_right hg];rfl) rfl rfl (by
        rfl) (Event.mk.injEq .. |>.mpr ⟨H34.pc,H34.sp,rfl,rfl⟩)
  have rest : Runs e m a (s34.setPC (s34.pc+(-56))) (checkLog e a (i+1) n) :=
    cont (checkedNext past ok) _ (H34.jump (-56) (by decide)) ⟨u.mem,u.x3,u.x5,u.x6,u.x7,u.x8,u.x9,u.x10,u.x11,rfl,rfl,rfl⟩
  obtain ⟨f,walk,post⟩ := rest
  exact ⟨f,step31 _ _ (step32 _ _ (step33 _ _ (step34 _ _ (walk)))),post⟩

private theorem advance {e : Env} {a : Args} {m : Lantern.Reference.Memory}
    (hg : ¬(shape a).late = true) (ha : admitted e m a) {i n : Nat}
    (s51 : State) (H51 : Ready e a 51 s51)
    (paid : Applied m a (i+1) s51.mem.read8)
    (x3 : get s51 3 = addr (a.out))
    (x5 : get s51 5 = addr (cursor a i))
    (x6 : get s51 6 = addr (funds a i))
    (x7 : get s51 7 = addr (n+1))
    (x8 : get s51 8 = addr (250000000))
    (x9 : get s51 9 = addr (1250000000))
    (x10 : get s51 10 = addr (1000000000))
    (x11 : get s51 11 = addr (32000000000))
    (cont : ∀ s, Ready e a 35 s → Paying m a (i+1) n s → Runs e m a s (payLog e a (i+1) n)) : Runs e m a s51 (quiet e 51 :: quiet e 52 :: quiet e 53 :: quiet e 54 :: payLog e a (i+1) n) := by
  let s52 := (put s51 5 (addr (cursor a (i+1)))).advancePC
  obtain ⟨step51,H52⟩ := logicalStep ha (s := s51) H51 5 (addr (cursor a (i+1)))
    (by decide) (by unfold lengthOf;rw [ite_eq_right hg];decide) (immOp .ADD 5 5 128) (by unfold instruction;rw [ite_eq_right hg];rfl) (by
      change (put s51 5 (AddWithCarry64 (get s51 5) 128 false).1).advancePC = _
      rw [addWithCarry64_false_res,show get s51 5 = addr (cursor a i) from x5,
        show cursor a (i+1) = cursor a i+128 by unfold cursor;omega]
      unfold addr;rw [BitVec.ofNat_add];rfl)
    (Event.mk.injEq .. |>.mpr ⟨H51.pc,H51.sp,rfl,rfl⟩) rfl rfl
  let s53 := (put s52 6 (addr (funds a (i+1)))).advancePC
  obtain ⟨step52,H53⟩ := logicalStep ha (s := s52) H52 6 (addr (funds a (i+1)))
    (by decide) (by unfold lengthOf;rw [ite_eq_right hg];decide) (immOp .ADD 6 6 8) (by unfold instruction;rw [ite_eq_right hg];rfl) (by
      change (put s52 6 (AddWithCarry64 (get s52 6) 8 false).1).advancePC = _
      rw [addWithCarry64_false_res,show get s52 6 = addr (funds a i) from x6,
        show funds a (i+1) = funds a i+8 by unfold funds;omega]
      unfold addr;rw [BitVec.ofNat_add];rfl)
    (Event.mk.injEq .. |>.mpr ⟨H52.pc,H52.sp,rfl,rfl⟩) rfl rfl
  let s54 := (put s53 7 (addr n)).advancePC
  obtain ⟨step53,H54⟩ := logicalStep ha (s := s53) H53 7 (addr n)
    (by decide) (by unfold lengthOf;rw [ite_eq_right hg];decide) (immOp .SUB 7 7 1) (by unfold instruction;rw [ite_eq_right hg];rfl) (by
      change (put s53 7 (AddWithCarry64 (get s53 7) (~~~1) true).1).advancePC = _
      rw [subResult,show get s53 7 = addr (n+1) from x7];unfold addr;rw [BitVec.ofNat_add];simp [BitVec.add_sub_cancel])
    (Event.mk.injEq .. |>.mpr ⟨H53.pc,H53.sp,rfl,rfl⟩) rfl rfl
  have step54 : Fragment e s54 (s54.setPC (s54.pc+(-76))) (quiet e 54) :=
    single ha.1 H54.mem.loaded H54.running H54.pc (by unfold lengthOf;rw [ite_eq_right hg];decide)
      (.b (-76)) (by unfold instruction;rw [ite_eq_right hg];rfl) rfl rfl (by
        rfl) (Event.mk.injEq .. |>.mpr ⟨H54.pc,H54.sp,rfl,rfl⟩)
  have rest : Runs e m a (s54.setPC (s54.pc+(-76))) (payLog e a (i+1) n) :=
    cont _ (H54.jump (-76) (by decide)) ⟨paid,x3,rfl,rfl,rfl,x8,x9,x10,x11⟩
  obtain ⟨f,walk,post⟩ := rest
  exact ⟨f,step51 _ _ (step52 _ _ (step53 _ _ (step54 _ _ (walk)))),post⟩

private theorem publishValue {e : Env} {a : Args} {m : Lantern.Reference.Memory}
    (hg : ¬(shape a).late = true) (he : Entry m a) (ha : admitted e m a)
    {i n : Nat} (count : i+(n+1) = a.count)
    (s50 : State) (H50 : Ready e a 50 s50) (u : Paying m a i (n+1) s50)
    (val : get s50 4 = addr (target a i)) (cont : ∀ s, Ready e a 35 s → Paying m a (i+1) n s → Runs e m a s (payLog e a (i+1) n)) :
    Runs e m a s50 (writeLog e 50 (cell a i) :: (quiet e 51 :: quiet e 52 :: quiet e 53 :: quiet e 54 :: payLog e a (i+1) n)) := by
  have hi : i < a.count := by omega
  have hb := he.bounds
  have hr := he.row hi
  have bound : target a i < 2^64 := by
    unfold target adjust cap;split
    · split <;> omega
    · omega
  obtain ⟨s51,step50,H51,wr,keep⟩ := storeNext ha (s := s50) H50 (r 4) 5 80 (cell a i) (target a i)
    (by unfold lengthOf;rw [ite_eq_right hg];decide) (by unfold instruction;rw [ite_eq_right hg];rfl) (by rw [u.x5,← BitVec.ofNat_add];rfl) val bound
    (by unfold Fits cell;omega) (fun _ h => .inr ⟨i,hi,h⟩)
  have rest := advance hg ha s51 H51 (u.paid.step he hi wr)
    ((keep 3).trans u.x3) ((keep 5).trans u.x5) ((keep 6).trans u.x6) ((keep 7).trans u.x7) ((keep 8).trans u.x8) ((keep 9).trans u.x9) ((keep 10).trans u.x10) ((keep 11).trans u.x11) cont
  obtain ⟨f,walk,post⟩ := rest
  exact ⟨f,step50 _ _ (walk),post⟩

private theorem clamp {e : Env} {a : Args} {m : Lantern.Reference.Memory}
    (hg : ¬(shape a).late = true) (he : Entry m a) (ha : admitted e m a)
    {i n : Nat} (count : i+(n+1) = a.count)
    (s47 : State) (H47 : Ready e a 47 s47) (u : Paying m a i (n+1) s47)
    (outside : leaves (a.bal i) (a.eff i)) (value : get s47 4 = addr (a.bal i - a.bal i % 1000000000))
    (lim : get s47 2 = addr (cap a i)) (cont : ∀ s, Ready e a 35 s → Paying m a (i+1) n s → Runs e m a s (payLog e a (i+1) n)) :
    Runs e m a s47 (writeBack e a i (quiet e 51 :: quiet e 52 :: quiet e 53 :: quiet e 54 :: payLog e a (i+1) n)) := by
  have hi : i < a.count := by omega
  have hb := he.bounds
  have hr := he.row hi
  have maxlt : cap a i < 2^64 := by unfold cap;split <;> decide
  let flags47 := (AddWithCarry64 (addr (cap a i)) (~~~(addr (a.bal i - a.bal i % 1000000000))) true).2
  let s48 := (s47.setPState flags47).advancePC
  have step47 : Fragment e s47 (s48) (quiet e 47) :=
    single ha.1 H47.mem.loaded H47.running H47.pc (by unfold lengthOf;rw [ite_eq_right hg];decide)
      (regOp .SUBS .xzr (r 2) (r 4)) (by unfold instruction;rw [ite_eq_right hg];rfl) rfl rfl (by
        rw [cmpStep,show get s47 2 = addr (cap a i) from lim,show get s47 4 = addr (a.bal i - a.bal i % 1000000000) from value] <;> rfl) (Event.mk.injEq .. |>.mpr ⟨H47.pc,H47.sp,rfl,rfl⟩)
  have H48 := H47.flags flags47
  have step48 : Fragment e s48 (if cap a i < a.bal i - a.bal i % 1000000000 then s48.advancePC else s48.setPC (s48.pc+8)) (quiet e 48) :=
    single ha.1 H48.mem.loaded H48.running H48.pc (by unfold lengthOf;rw [ite_eq_right hg];decide)
      (.bCond .CS 8) (by unfold instruction;rw [ite_eq_right hg];rfl) rfl rfl (by
        change (if ConditionHolds .CS flags47 then s48.setPC (s48.pc+8) else s48.advancePC) = _
        unfold flags47
        have eq : (addr (cap a i)).toNat < (addr (a.bal i - a.bal i % 1000000000)).toNat ↔ cap a i < a.bal i - a.bal i % 1000000000 := by rw [BitVec.toNat_ofNat,BitVec.toNat_ofNat,Nat.mod_eq_of_lt (by omega : (cap a i) < 2^64),Nat.mod_eq_of_lt (by omega : (a.bal i - a.bal i % 1000000000) < 2^64)]
        simp only [ConditionHolds,subC,decide_eq_true_eq,← Nat.not_lt,eq,ite_not]) (Event.mk.injEq .. |>.mpr ⟨H48.pc,H48.sp,rfl,rfl⟩)
  let s49 := s48.advancePC
  have H49 : Ready e a 49 s49 := H48.follow
  let s50 := (put s49 4 (addr (cap a i))).advancePC
  obtain ⟨step49,H50⟩ := logicalStep ha (s := s49) H49 4 (addr (cap a i))
    (by decide) (by unfold lengthOf;rw [ite_eq_right hg];decide) (.logicalShift .W64 .ORR (r 4) .xzr (r 2) .LSL 0) (by unfold instruction;rw [ite_eq_right hg];rfl) (by change (put s49 4 (0#64 ||| (get s49 2 <<< 0))).advancePC = _;simp only [BitVec.shiftLeft_zero,BitVec.zero_or];rw [show get s49 2 = addr (cap a i) from lim])
    (Event.mk.injEq .. |>.mpr ⟨H49.pc,H49.sp,rfl,rfl⟩) rfl rfl
  have rest : Runs e m a (if cap a i < a.bal i - a.bal i % 1000000000 then s48.advancePC else s48.setPC (s48.pc+8))
      (if cap a i < a.bal i - a.bal i % 1000000000 then quiet e 49 :: writeLog e 50 (cell a i) :: (quiet e 51 :: quiet e 52 :: quiet e 53 :: quiet e 54 :: payLog e a (i+1) n) else writeLog e 50 (cell a i) :: (quiet e 51 :: quiet e 52 :: quiet e 53 :: quiet e 54 :: payLog e a (i+1) n)) := by
    by_cases lt : cap a i < a.bal i - a.bal i % 1000000000
    · simp only [lt,ite_true]
      have rest := publishValue hg he ha count _ H50 ⟨u.paid,u.x3,u.x5,u.x6,u.x7,u.x8,u.x9,u.x10,u.x11⟩
        (by rw [rounded outside,Nat.min_eq_right (by omega)];rfl) cont
      obtain ⟨f,walk,post⟩ := rest
      exact ⟨f,step49 _ _ (walk),post⟩
    · simp only [lt,ite_false]
      exact publishValue hg he ha count _ (H48.jump 8 (by decide)) ⟨u.paid,u.x3,u.x5,u.x6,u.x7,u.x8,u.x9,u.x10,u.x11⟩
        (by rw [rounded outside,Nat.min_eq_left (by omega)];exact value) cont
  obtain ⟨f,walk,post⟩ := rest
  exact ⟨f,step47 _ _ (step48 _ _ (walk)),post⟩

private theorem adjustValue {e : Env} {a : Args} {m : Lantern.Reference.Memory}
    (hg : ¬(shape a).late = true) (he : Entry m a) (ha : admitted e m a)
    {i n : Nat} (count : i+(n+1) = a.count)
    (s44 : State) (H44 : Ready e a 44 s44) (u : Paying m a i (n+1) s44)
    (value : get s44 1 = addr (a.bal i))
    (outside : leaves (a.bal i) (a.eff i)) (cont : ∀ s, Ready e a 35 s → Paying m a (i+1) n s → Runs e m a s (payLog e a (i+1) n)) :
    Runs e m a s44 (changeLog e a i (quiet e 51 :: quiet e 52 :: quiet e 53 :: quiet e 54 :: payLog e a (i+1) n)) := by
  have hi : i < a.count := by omega
  have hb := he.bounds
  have hr := he.row hi
  let s45 := (put s44 4 (addr (a.bal i / 1000000000))).advancePC
  obtain ⟨step44,H45⟩ := logicalStep ha (s := s44) H44 4 (addr (a.bal i / 1000000000))
    (by decide) (by unfold lengthOf;rw [ite_eq_right hg];decide) (.dataProc2 .W64 .UDIV (r 4) (r 1) (r 10)) (by unfold instruction;rw [ite_eq_right hg];rfl) (by
      change (put s44 4 (if get s44 10 == 0 then 0 else get s44 1 / get s44 10)).advancePC = _
      rw [u.x10,value]
      have eq : addr (a.bal i) / addr 1000000000 = addr (a.bal i / 1000000000) := by
        apply BitVec.eq_of_toNat_eq
        have := Nat.div_le_self (a.bal i) 1000000000
        rw [BitVec.toNat_udiv,BitVec.toNat_ofNat,Nat.mod_eq_of_lt hr.2.2.2.2.1,
          show (addr 1000000000).toNat = 1000000000 from rfl,BitVec.toNat_ofNat,Nat.mod_eq_of_lt (by omega)]
      rw [eq];rfl)
    (Event.mk.injEq .. |>.mpr ⟨H44.pc,H44.sp,rfl,rfl⟩) rfl rfl
  let s46 := (put s45 4 (addr (a.bal i - a.bal i % 1000000000))).advancePC
  obtain ⟨step45,H46⟩ := logicalStep ha (s := s45) H45 4 (addr (a.bal i - a.bal i % 1000000000))
    (by decide) (by unfold lengthOf;rw [ite_eq_right hg];decide) (.dataProc3 .W64 .MADD (r 4) (r 4) (r 10) .xzr) (by unfold instruction;rw [ite_eq_right hg];rfl) (by
      change (put s45 4 (0#64 + get s45 4 * get s45 10)).advancePC = _
      rw [BitVec.zero_add,show get s45 10 = addr 1000000000 from u.x10,
        show get s45 4 = addr (a.bal i / 1000000000) from rfl,← BitVec.ofNat_mul,
        show a.bal i / 1000000000 * 1000000000 = a.bal i - a.bal i % 1000000000 by
          rw [Nat.mul_comm];have := Nat.mod_add_div (a.bal i) 1000000000;omega])
    (Event.mk.injEq .. |>.mpr ⟨H45.pc,H45.sp,rfl,rfl⟩) rfl rfl
  let s47 := (put s46 2 (addr 32000000000)).advancePC
  obtain ⟨step46,H47⟩ := logicalStep ha (s := s46) H46 2 (addr 32000000000)
    (by decide) (by unfold lengthOf;rw [ite_eq_right hg];decide) (.logicalShift .W64 .ORR (r 2) .xzr (r 11) .LSL 0) (by unfold instruction;rw [ite_eq_right hg];rfl) (by change (put s46 2 (0#64 ||| (get s46 11 <<< 0))).advancePC = _;simp only [BitVec.shiftLeft_zero,BitVec.zero_or];rw [show get s46 11 = addr 32000000000 from u.x11])
    (Event.mk.injEq .. |>.mpr ⟨H46.pc,H46.sp,rfl,rfl⟩) rfl rfl
  have cl : cap a i = 32000000000 := ite_eq_right (fun h => hg h.1)
  have rest := clamp hg he ha count _ H47 ⟨u.paid,u.x3,u.x5,u.x6,u.x7,u.x8,u.x9,u.x10,u.x11⟩ outside rfl (by rw [cl];rfl) cont
  obtain ⟨f,walk,post⟩ := rest
  exact ⟨f,step44 _ _ (step45 _ _ (step46 _ _ (walk))),post⟩

private theorem applyRow {e : Env} {a : Args} {m : Lantern.Reference.Memory}
    (hg : ¬(shape a).late = true) (he : Entry m a) (ha : admitted e m a)
    {i n : Nat} (count : i+(n+1) = a.count)
    (s36 : State) (H36 : Ready e a 36 s36) (u : Paying m a i (n+1) s36)
    (ok : allValid a) (cont : ∀ s, Ready e a 35 s → Paying m a (i+1) n s → Runs e m a s (payLog e a (i+1) n)) :
    Runs e m a s36 (readLog e 36 (funds a i) :: readLog e 37 (cell a i) :: quiet e 38 :: quiet e 39 :: quiet e 40 :: if a.bal i + 250000000 < a.eff i then changeLog e a i (quiet e 51 :: quiet e 52 :: quiet e 53 :: quiet e 54 :: payLog e a (i+1) n) else (quiet e 41 :: quiet e 42 :: quiet e 43 :: if a.eff i + 1250000000 < a.bal i then changeLog e a i (quiet e 51 :: quiet e 52 :: quiet e 53 :: quiet e 54 :: payLog e a (i+1) n) else (quiet e 51 :: quiet e 52 :: quiet e 53 :: quiet e 54 :: payLog e a (i+1) n))) := by
  have hi : i < a.count := by omega
  have hb := he.bounds
  have hr := he.row hi
  have sums := ok i hi
  unfold safe at sums
  obtain ⟨step36,H37⟩ := readStep ha (s := s36) H36 1 6 0 (funds a i)
    (by decide) (by unfold lengthOf;rw [ite_eq_right hg];decide) (by unfold instruction;rw [ite_eq_right hg];rfl) (by have src : get s36 6 = addr (funds a i) := u.x6;rw [src,← BitVec.ofNat_add];rfl) (fun j hj => (by change Readable a _;rw [← BitVec.ofNat_add];unfold Readable Within;rw [BitVec.toNat_ofNat,Nat.mod_eq_of_lt (by omega)];omega))
  have val36 : u64At s36.mem.read8 (funds a i) = a.bal i := by
    exact (u.paid.reads he hi).1
  rw [val36] at step36 H37
  let s37 := (put s36 1 (addr (a.bal i))).advancePC
  obtain ⟨step37,H38⟩ := readStep ha (s := s37) H37 2 5 80 (cell a i)
    (by decide) (by unfold lengthOf;rw [ite_eq_right hg];decide) (by unfold instruction;rw [ite_eq_right hg];rfl) (by have src : get s37 5 = addr (cursor a i) := u.x5;rw [src,← BitVec.ofNat_add];rfl) (fun j hj => (by change Readable a _;rw [← BitVec.ofNat_add];unfold Readable Within;unfold cell;rw [BitVec.toNat_ofNat,Nat.mod_eq_of_lt (by omega)];omega))
  have val37 : u64At s37.mem.read8 (cell a i) = a.eff i := by
    exact (u.paid.reads he hi).2.1
  rw [val37] at step37 H38
  let s38 := (put s37 2 (addr (a.eff i))).advancePC
  let s39 := (put s38 4 (addr (a.bal i + 250000000))).advancePC
  obtain ⟨step38,H39⟩ := logicalStep ha (s := s38) H38 4 (addr (a.bal i + 250000000))
    (by decide) (by unfold lengthOf;rw [ite_eq_right hg];decide) (regOp .ADD (r 4) (r 1) (r 8)) (by unfold instruction;rw [ite_eq_right hg];rfl) (by
      rw [addRegStep,show get s38 1 = addr (a.bal i) from rfl,
        show get s38 8 = addr 250000000 from u.x8,← BitVec.ofNat_add])
    (Event.mk.injEq .. |>.mpr ⟨H38.pc,H38.sp,rfl,rfl⟩) rfl rfl
  let flags39 := (AddWithCarry64 (addr (a.bal i + 250000000)) (~~~(addr (a.eff i))) true).2
  let s40 := (s39.setPState flags39).advancePC
  have step39 : Fragment e s39 (s40) (quiet e 39) :=
    single ha.1 H39.mem.loaded H39.running H39.pc (by unfold lengthOf;rw [ite_eq_right hg];decide)
      (regOp .SUBS .xzr (r 4) (r 2)) (by unfold instruction;rw [ite_eq_right hg];rfl) rfl rfl (by
        rw [cmpStep,show get s39 4 = addr (a.bal i + 250000000) from rfl,show get s39 2 = addr (a.eff i) from rfl] <;> rfl) (Event.mk.injEq .. |>.mpr ⟨H39.pc,H39.sp,rfl,rfl⟩)
  have H40 := H39.flags flags39
  have step40 : Fragment e s40 (if a.bal i + 250000000 < a.eff i then s40.setPC (s40.pc+16) else s40.advancePC) (quiet e 40) :=
    single ha.1 H40.mem.loaded H40.running H40.pc (by unfold lengthOf;rw [ite_eq_right hg];decide)
      (.bCond .CC 16) (by unfold instruction;rw [ite_eq_right hg];rfl) rfl rfl (by
        change (if ConditionHolds .CC flags39 then s40.setPC (s40.pc+16) else s40.advancePC) = _
        unfold flags39
        have eq : (addr (a.bal i + 250000000)).toNat < (addr (a.eff i)).toNat ↔ a.bal i + 250000000 < a.eff i := by rw [BitVec.toNat_ofNat,BitVec.toNat_ofNat,Nat.mod_eq_of_lt (by omega : (a.bal i + 250000000) < 2^64),Nat.mod_eq_of_lt (by omega : (a.eff i) < 2^64)]
        simp only [condCC,BitVec.lt_def,decide_eq_true_eq,eq]) (Event.mk.injEq .. |>.mpr ⟨H40.pc,H40.sp,rfl,rfl⟩)
  have rest : Runs e m a (if a.bal i + 250000000 < a.eff i then s40.setPC (s40.pc+16) else s40.advancePC) (if a.bal i + 250000000 < a.eff i then changeLog e a i (quiet e 51 :: quiet e 52 :: quiet e 53 :: quiet e 54 :: payLog e a (i+1) n) else (quiet e 41 :: quiet e 42 :: quiet e 43 :: if a.eff i + 1250000000 < a.bal i then changeLog e a i (quiet e 51 :: quiet e 52 :: quiet e 53 :: quiet e 54 :: payLog e a (i+1) n) else (quiet e 51 :: quiet e 52 :: quiet e 53 :: quiet e 54 :: payLog e a (i+1) n))) := by
    by_cases down : a.bal i + 250000000 < a.eff i
    · simp only [down,ite_true]
      exact adjustValue hg he ha count _ (H40.jump 16 (by decide)) ⟨u.paid,u.x3,u.x5,u.x6,u.x7,u.x8,u.x9,u.x10,u.x11⟩ rfl (Or.inl down) cont
    · simp only [down,ite_false]
      let s41 := s40.advancePC
      have H41 : Ready e a 41 s41 := H40.follow
      let s42 := (put s41 4 (addr (a.eff i + 1250000000))).advancePC
      obtain ⟨step41,H42⟩ := logicalStep ha (s := s41) H41 4 (addr (a.eff i + 1250000000))
        (by decide) (by unfold lengthOf;rw [ite_eq_right hg];decide) (regOp .ADD (r 4) (r 2) (r 9)) (by unfold instruction;rw [ite_eq_right hg];rfl) (by
          rw [addRegStep,show get s41 2 = addr (a.eff i) from rfl,
            show get s41 9 = addr 1250000000 from u.x9,← BitVec.ofNat_add])
        (Event.mk.injEq .. |>.mpr ⟨H41.pc,H41.sp,rfl,rfl⟩) rfl rfl
      let flags42 := (AddWithCarry64 (addr (a.eff i + 1250000000)) (~~~(addr (a.bal i))) true).2
      let s43 := (s42.setPState flags42).advancePC
      have step42 : Fragment e s42 (s43) (quiet e 42) :=
        single ha.1 H42.mem.loaded H42.running H42.pc (by unfold lengthOf;rw [ite_eq_right hg];decide)
          (regOp .SUBS .xzr (r 4) (r 1)) (by unfold instruction;rw [ite_eq_right hg];rfl) rfl rfl (by
            rw [cmpStep,show get s42 4 = addr (a.eff i + 1250000000) from rfl,show get s42 1 = addr (a.bal i) from rfl] <;> rfl) (Event.mk.injEq .. |>.mpr ⟨H42.pc,H42.sp,rfl,rfl⟩)
      have H43 := H42.flags flags42
      have step43 : Fragment e s43 (if a.eff i + 1250000000 < a.bal i then s43.advancePC else s43.setPC (s43.pc+32)) (quiet e 43) :=
        single ha.1 H43.mem.loaded H43.running H43.pc (by unfold lengthOf;rw [ite_eq_right hg];decide)
          (.bCond .CS 32) (by unfold instruction;rw [ite_eq_right hg];rfl) rfl rfl (by
            change (if ConditionHolds .CS flags42 then s43.setPC (s43.pc+32) else s43.advancePC) = _
            unfold flags42
            have eq : (addr (a.eff i + 1250000000)).toNat < (addr (a.bal i)).toNat ↔ a.eff i + 1250000000 < a.bal i := by rw [BitVec.toNat_ofNat,BitVec.toNat_ofNat,Nat.mod_eq_of_lt (by omega : (a.eff i + 1250000000) < 2^64),Nat.mod_eq_of_lt (by omega : (a.bal i) < 2^64)]
            simp only [ConditionHolds,subC,decide_eq_true_eq,← Nat.not_lt,eq,ite_not]) (Event.mk.injEq .. |>.mpr ⟨H43.pc,H43.sp,rfl,rfl⟩)
      have rest : Runs e m a (if a.eff i + 1250000000 < a.bal i then s43.advancePC else s43.setPC (s43.pc+32)) (if a.eff i + 1250000000 < a.bal i then changeLog e a i (quiet e 51 :: quiet e 52 :: quiet e 53 :: quiet e 54 :: payLog e a (i+1) n) else (quiet e 51 :: quiet e 52 :: quiet e 53 :: quiet e 54 :: payLog e a (i+1) n)) := by
        by_cases up : a.eff i + 1250000000 < a.bal i
        · simp only [up,ite_true]
          exact adjustValue hg he ha count _ H43.follow ⟨u.paid,u.x3,u.x5,u.x6,u.x7,u.x8,u.x9,u.x10,u.x11⟩ rfl (Or.inr up) cont
        · simp only [up,ite_false]
          exact advance hg ha _ (H43.jump 32 (by decide))
            (u.paid.stay he hi (fun h => h.elim down up)) u.x3 u.x5 u.x6 u.x7 u.x8 u.x9 u.x10 u.x11 cont
      obtain ⟨f,walk,post⟩ := rest
      exact ⟨f,step41 _ _ (step42 _ _ (step43 _ _ (walk))),post⟩
  obtain ⟨f,walk,post⟩ := rest
  exact ⟨f,step36 _ _ (step37 _ _ (step38 _ _ (step39 _ _ (step40 _ _ (walk))))),post⟩

private theorem checkRow {e : Env} {a : Args} {m : Lantern.Reference.Memory}
    (hg : ¬(shape a).late = true) (he : Entry m a) (ha : admitted e m a)
    {i n : Nat} (count : i+(n+1) = a.count)
    (s21 : State) (H21 : Ready e a 21 s21) (u : Checking m a i (n+1) s21)
    (past : validThrough a i) (cont : validThrough a (i+1) → ∀ s, Ready e a 20 s → Checking m a (i+1) n s → Runs e m a s (checkLog e a (i+1) n)) :
    Runs e m a s21 (readLog e 21 (funds a i) :: readLog e 22 (cell a i) :: quiet e 23 :: quiet e 24 :: quiet e 25 :: if a.bal i + 250000000 < 2^64 then (if a.bal i + 250000000 < a.eff i then quiet e 26 :: quiet e 27 :: (quiet e 31 :: quiet e 32 :: quiet e 33 :: quiet e 34 :: checkLog e a (i+1) n) else (quiet e 26 :: quiet e 27 :: quiet e 28 :: quiet e 29 :: quiet e 30 :: if a.eff i + 1250000000 < 2^64 then (quiet e 31 :: quiet e 32 :: quiet e 33 :: quiet e 34 :: checkLog e a (i+1) n) else stop e a)) else stop e a) := by
  have hi : i < a.count := by omega
  have hb := he.bounds
  have hr := he.row hi
  obtain ⟨step21,H22⟩ := readStep ha (s := s21) H21 1 14 0 (funds a i)
    (by decide) (by unfold lengthOf;rw [ite_eq_right hg];decide) (by unfold instruction;rw [ite_eq_right hg];rfl) (by have src : get s21 14 = addr (funds a i) := u.x14;rw [src,← BitVec.ofNat_add];rfl) (fun j hj => (by change Readable a _;rw [← BitVec.ofNat_add];unfold Readable Within;rw [BitVec.toNat_ofNat,Nat.mod_eq_of_lt (by omega)];omega))
  have val21 : u64At s21.mem.read8 (funds a i) = a.bal i := by
    change u64At s21.mem.read8 _ = _;rw [u.mem,he.balance i hi]
  rw [val21] at step21 H22
  let s22 := (put s21 1 (addr (a.bal i))).advancePC
  obtain ⟨step22,H23⟩ := readStep ha (s := s22) H22 2 13 80 (cell a i)
    (by decide) (by unfold lengthOf;rw [ite_eq_right hg];decide) (by unfold instruction;rw [ite_eq_right hg];rfl) (by have src : get s22 13 = addr (cursor a i) := u.x13;rw [src,← BitVec.ofNat_add];rfl) (fun j hj => (by change Readable a _;rw [← BitVec.ofNat_add];unfold Readable Within;unfold cell;rw [BitVec.toNat_ofNat,Nat.mod_eq_of_lt (by omega)];omega))
  have val22 : u64At s22.mem.read8 (cell a i) = a.eff i := by
    change u64At s21.mem.read8 _ = _;rw [u.mem,he.effective i hi]
  rw [val22] at step22 H23
  let s23 := (put s22 2 (addr (a.eff i))).advancePC
  let s24 := (put s23 4 (addr (a.bal i + 250000000))).advancePC
  obtain ⟨step23,H24⟩ := logicalStep ha (s := s23) H23 4 (addr (a.bal i + 250000000))
    (by decide) (by unfold lengthOf;rw [ite_eq_right hg];decide) (regOp .ADD (r 4) (r 1) (r 8)) (by unfold instruction;rw [ite_eq_right hg];rfl) (by
      rw [addRegStep,show get s23 1 = addr (a.bal i) from rfl,
        show get s23 8 = addr 250000000 from u.x8,← BitVec.ofNat_add])
    (Event.mk.injEq .. |>.mpr ⟨H23.pc,H23.sp,rfl,rfl⟩) rfl rfl
  let flags24 := (AddWithCarry64 (addr (a.bal i + 250000000)) (~~~(addr (a.bal i))) true).2
  let s25 := (s24.setPState flags24).advancePC
  have step24 : Fragment e s24 (s25) (quiet e 24) :=
    single ha.1 H24.mem.loaded H24.running H24.pc (by unfold lengthOf;rw [ite_eq_right hg];decide)
      (regOp .SUBS .xzr (r 4) (r 1)) (by unfold instruction;rw [ite_eq_right hg];rfl) rfl rfl (by
        rw [cmpStep,show get s24 4 = addr (a.bal i + 250000000) from rfl,show get s24 1 = addr (a.bal i) from rfl] <;> rfl) (Event.mk.injEq .. |>.mpr ⟨H24.pc,H24.sp,rfl,rfl⟩)
  have H25 := H24.flags flags24
  have step25 : Fragment e s25 (if ¬ a.bal i + 250000000 < 2^64 then s25.setPC (s25.pc+136) else s25.advancePC) (quiet e 25) :=
    single ha.1 H25.mem.loaded H25.running H25.pc (by unfold lengthOf;rw [ite_eq_right hg];decide)
      (.bCond .CC 136) (by unfold instruction;rw [ite_eq_right hg];rfl) rfl rfl (by
        change (if ConditionHolds .CC flags24 then s25.setPC (s25.pc+136) else s25.advancePC) = _
        unfold flags24
        have eq : (addr (a.bal i + 250000000)).toNat < (addr (a.bal i)).toNat ↔ ¬ a.bal i + 250000000 < 2^64 := by exact overflow _ _ (by omega) (by decide) (by decide)
        simp only [condCC,BitVec.lt_def,decide_eq_true_eq,eq]) (Event.mk.injEq .. |>.mpr ⟨H25.pc,H25.sp,rfl,rfl⟩)
  have rest : Runs e m a (if ¬ a.bal i + 250000000 < 2^64 then s25.setPC (s25.pc+136) else s25.advancePC) (if a.bal i + 250000000 < 2^64 then (if a.bal i + 250000000 < a.eff i then quiet e 26 :: quiet e 27 :: (quiet e 31 :: quiet e 32 :: quiet e 33 :: quiet e 34 :: checkLog e a (i+1) n) else (quiet e 26 :: quiet e 27 :: quiet e 28 :: quiet e 29 :: quiet e 30 :: if a.eff i + 1250000000 < 2^64 then (quiet e 31 :: quiet e 32 :: quiet e 33 :: quiet e 34 :: checkLog e a (i+1) n) else stop e a)) else stop e a) := by
    by_cases ok : a.bal i + 250000000 < 2^64
    · simp only [ok,not_true_eq_false,ite_true,ite_false]
      let s26 := s25.advancePC
      have H26 : Ready e a 26 s26 := H25.follow
      let flags26 := (AddWithCarry64 (addr (a.bal i + 250000000)) (~~~(addr (a.eff i))) true).2
      let s27 := (s26.setPState flags26).advancePC
      have step26 : Fragment e s26 (s27) (quiet e 26) :=
        single ha.1 H26.mem.loaded H26.running H26.pc (by unfold lengthOf;rw [ite_eq_right hg];decide)
          (regOp .SUBS .xzr (r 4) (r 2)) (by unfold instruction;rw [ite_eq_right hg];rfl) rfl rfl (by
            rw [cmpStep,show get s26 4 = addr (a.bal i + 250000000) from rfl,show get s26 2 = addr (a.eff i) from rfl] <;> rfl) (Event.mk.injEq .. |>.mpr ⟨H26.pc,H26.sp,rfl,rfl⟩)
      have H27 := H26.flags flags26
      have step27 : Fragment e s27 (if a.bal i + 250000000 < a.eff i then s27.setPC (s27.pc+16) else s27.advancePC) (quiet e 27) :=
        single ha.1 H27.mem.loaded H27.running H27.pc (by unfold lengthOf;rw [ite_eq_right hg];decide)
          (.bCond .CC 16) (by unfold instruction;rw [ite_eq_right hg];rfl) rfl rfl (by
            change (if ConditionHolds .CC flags26 then s27.setPC (s27.pc+16) else s27.advancePC) = _
            unfold flags26
            have eq : (addr (a.bal i + 250000000)).toNat < (addr (a.eff i)).toNat ↔ a.bal i + 250000000 < a.eff i := by rw [BitVec.toNat_ofNat,BitVec.toNat_ofNat,Nat.mod_eq_of_lt (by omega : (a.bal i + 250000000) < 2^64),Nat.mod_eq_of_lt (by omega : (a.eff i) < 2^64)]
            simp only [condCC,BitVec.lt_def,decide_eq_true_eq,eq]) (Event.mk.injEq .. |>.mpr ⟨H27.pc,H27.sp,rfl,rfl⟩)
      have rest : Runs e m a (if a.bal i + 250000000 < a.eff i then s27.setPC (s27.pc+16) else s27.advancePC) (if a.bal i + 250000000 < a.eff i then (quiet e 31 :: quiet e 32 :: quiet e 33 :: quiet e 34 :: checkLog e a (i+1) n)
          else quiet e 28 :: quiet e 29 :: quiet e 30 :: if a.eff i + 1250000000 < 2^64 then (quiet e 31 :: quiet e 32 :: quiet e 33 :: quiet e 34 :: checkLog e a (i+1) n) else stop e a) := by
        by_cases down : a.bal i + 250000000 < a.eff i
        · simp only [down,ite_true]
          exact advanceCheck hg he ha count _ (H27.jump 16 (by decide)) ⟨u.mem,u.x3,u.x5,u.x6,u.x7,u.x8,u.x9,u.x10,u.x11,u.x13,u.x14,u.x15⟩ ⟨ok,Or.inl down⟩ past cont
        · simp only [down,ite_false]
          let s28 := s27.advancePC
          have H28 : Ready e a 28 s28 := H27.follow
          let s29 := (put s28 4 (addr (a.eff i + 1250000000))).advancePC
          obtain ⟨step28,H29⟩ := logicalStep ha (s := s28) H28 4 (addr (a.eff i + 1250000000))
            (by decide) (by unfold lengthOf;rw [ite_eq_right hg];decide) (regOp .ADD (r 4) (r 2) (r 9)) (by unfold instruction;rw [ite_eq_right hg];rfl) (by
              rw [addRegStep,show get s28 2 = addr (a.eff i) from rfl,
                show get s28 9 = addr 1250000000 from u.x9,← BitVec.ofNat_add])
            (Event.mk.injEq .. |>.mpr ⟨H28.pc,H28.sp,rfl,rfl⟩) rfl rfl
          let flags29 := (AddWithCarry64 (addr (a.eff i + 1250000000)) (~~~(addr (a.eff i))) true).2
          let s30 := (s29.setPState flags29).advancePC
          have step29 : Fragment e s29 (s30) (quiet e 29) :=
            single ha.1 H29.mem.loaded H29.running H29.pc (by unfold lengthOf;rw [ite_eq_right hg];decide)
              (regOp .SUBS .xzr (r 4) (r 2)) (by unfold instruction;rw [ite_eq_right hg];rfl) rfl rfl (by
                rw [cmpStep,show get s29 4 = addr (a.eff i + 1250000000) from rfl,show get s29 2 = addr (a.eff i) from rfl] <;> rfl) (Event.mk.injEq .. |>.mpr ⟨H29.pc,H29.sp,rfl,rfl⟩)
          have H30 := H29.flags flags29
          have step30 : Fragment e s30 (if ¬ a.eff i + 1250000000 < 2^64 then s30.setPC (s30.pc+116) else s30.advancePC) (quiet e 30) :=
            single ha.1 H30.mem.loaded H30.running H30.pc (by unfold lengthOf;rw [ite_eq_right hg];decide)
              (.bCond .CC 116) (by unfold instruction;rw [ite_eq_right hg];rfl) rfl rfl (by
                change (if ConditionHolds .CC flags29 then s30.setPC (s30.pc+116) else s30.advancePC) = _
                unfold flags29
                have eq : (addr (a.eff i + 1250000000)).toNat < (addr (a.eff i)).toNat ↔ ¬ a.eff i + 1250000000 < 2^64 := by exact overflow _ _ (by omega) (by decide) (by decide)
                simp only [condCC,BitVec.lt_def,decide_eq_true_eq,eq]) (Event.mk.injEq .. |>.mpr ⟨H30.pc,H30.sp,rfl,rfl⟩)
          have rest : Runs e m a (if ¬ a.eff i + 1250000000 < 2^64 then s30.setPC (s30.pc+116) else s30.advancePC)
              (if a.eff i + 1250000000 < 2^64 then (quiet e 31 :: quiet e 32 :: quiet e 33 :: quiet e 34 :: checkLog e a (i+1) n) else stop e a) := by
            by_cases up : a.eff i + 1250000000 < 2^64
            · simp only [up,not_true_eq_false,ite_true,ite_false]
              exact advanceCheck hg he ha count _ H30.follow ⟨u.mem,u.x3,u.x5,u.x6,u.x7,u.x8,u.x9,u.x10,u.x11,u.x13,u.x14,u.x15⟩ ⟨ok,Or.inr up⟩ past cont
            · simp only [up,not_false_eq_true,ite_true,ite_false]
              exact endstop hg he ha _ (H30.jump 116 (by decide)) u.x3
                (fun h => up ((h i hi).2.resolve_left down)) u.mem
          obtain ⟨f,walk,post⟩ := rest
          exact ⟨f,step28 _ _ (step29 _ _ (step30 _ _ (walk))),post⟩
      by_cases down : a.bal i + 250000000 < a.eff i
      · simp only [down,ite_true] at step27 rest ⊢
        obtain ⟨f,walk,post⟩ := rest
        exact ⟨f,step26 _ _ (step27 _ _ (walk)),post⟩
      · simp only [down,ite_false] at step27 rest ⊢
        obtain ⟨f,walk,post⟩ := rest
        exact ⟨f,step26 _ _ (step27 _ _ (walk)),post⟩
    · simp only [ok,not_false_eq_true,ite_true,ite_false]
      exact endstop hg he ha _ (H25.jump 136 (by decide)) u.x3
        (fun h => ok (h i hi).1) u.mem
  obtain ⟨f,walk,post⟩ := rest
  exact ⟨f,step21 _ _ (step22 _ _ (step23 _ _ (step24 _ _ (step25 _ _ (walk))))),post⟩

private theorem payLoop {e : Env} {a : Args} {m : Lantern.Reference.Memory}
    (hg : ¬(shape a).late = true) (he : Entry m a) (ha : admitted e m a) (n i : Nat) (count : i+n = a.count)
    (s35 : State) (H35 : Ready e a 35 s35) (u : Paying m a i n s35) (ok : allValid a) :
    Runs e m a s35 (payLog e a i n) := by
  have hb := he.bounds
  induction n generalizing i s35 with
  | zero =>
    have step35 : Fragment e s35 (s35.setPC (s35.pc+80)) (quiet e 35) :=
      single ha.1 H35.mem.loaded H35.running H35.pc (by unfold lengthOf;rw [ite_eq_right hg];decide)
        (.cbz .W64 false (r 7) 80) (by unfold instruction;rw [ite_eq_right hg];rfl) rfl rfl (by
          change (if get s35 7 == 0 then s35.setPC (s35.pc+80) else s35.advancePC) = _
          rw [u.x7];rfl) (Event.mk.injEq .. |>.mpr ⟨H35.pc,H35.sp,rfl,rfl⟩)
    have eq : i = a.count := by omega
    subst i
    have rest := endsuccess hg he ha _ (H35.jump 80 (by decide)) u.x3 ok u.paid
    obtain ⟨f,walk,post⟩ := rest
    exact ⟨f,step35 _ _ (walk),post⟩
  | succ n ih =>
    have step35 : Fragment e s35 (s35.advancePC) (quiet e 35) :=
      single ha.1 H35.mem.loaded H35.running H35.pc (by unfold lengthOf;rw [ite_eq_right hg];decide)
        (.cbz .W64 false (r 7) 80) (by unfold instruction;rw [ite_eq_right hg];rfl) rfl rfl (by
          change (if get s35 7 == 0 then s35.setPC (s35.pc+80) else s35.advancePC) = _
          have nz : addr (n+1) ≠ 0 := fun h => Nat.succ_ne_zero n ((natEq (n+1) 0 (by omega) (by decide)).mp h)
          simp only [u.x7,beq_iff_eq,nz,ite_false]) (Event.mk.injEq .. |>.mpr ⟨H35.pc,H35.sp,rfl,rfl⟩)
    have rest := applyRow hg he ha count _ H35.follow ⟨u.paid,u.x3,u.x5,u.x6,u.x7,u.x8,u.x9,u.x10,u.x11⟩ ok
      (fun t ht paid => ih (i+1) (by omega) t ht paid)
    obtain ⟨f,walk,post⟩ := rest
    exact ⟨f,step35 _ _ (walk),post⟩

private theorem checkLoop {e : Env} {a : Args} {m : Lantern.Reference.Memory}
    (hg : ¬(shape a).late = true) (he : Entry m a) (ha : admitted e m a) (n i : Nat) (count : i+n = a.count)
    (s20 : State) (H20 : Ready e a 20 s20) (u : Checking m a i n s20) (past : validThrough a i) :
    Runs e m a s20 (checkLog e a i n) := by
  have hb := he.bounds
  induction n generalizing i s20 with
  | zero =>
    have step20 : Fragment e s20 (s20.setPC (s20.pc+60)) (quiet e 20) :=
      single ha.1 H20.mem.loaded H20.running H20.pc (by unfold lengthOf;rw [ite_eq_right hg];decide)
        (.cbz .W64 false (r 15) 60) (by unfold instruction;rw [ite_eq_right hg];rfl) rfl rfl (by
          change (if get s20 15 == 0 then s20.setPC (s20.pc+60) else s20.advancePC) = _
          rw [u.x15];rfl) (Event.mk.injEq .. |>.mpr ⟨H20.pc,H20.sp,rfl,rfl⟩)
    have eq : i = a.count := by omega
    subst i
    have r : Applied m a 0 s20.mem.read8 := by rw [u.mem];exact start m a
    have rest := payLoop hg he ha a.count 0 (by omega) _ (H20.jump 60 (by decide))
      ⟨r,u.x3,u.x5,u.x6,u.x7,u.x8,u.x9,u.x10,u.x11⟩ past
    obtain ⟨f,walk,post⟩ := rest
    exact ⟨f,step20 _ _ (walk),post⟩
  | succ n ih =>
    have step20 : Fragment e s20 (s20.advancePC) (quiet e 20) :=
      single ha.1 H20.mem.loaded H20.running H20.pc (by unfold lengthOf;rw [ite_eq_right hg];decide)
        (.cbz .W64 false (r 15) 60) (by unfold instruction;rw [ite_eq_right hg];rfl) rfl rfl (by
          change (if get s20 15 == 0 then s20.setPC (s20.pc+60) else s20.advancePC) = _
          have nz : addr (n+1) ≠ 0 := fun h => Nat.succ_ne_zero n ((natEq (n+1) 0 (by omega) (by decide)).mp h)
          simp only [u.x15,beq_iff_eq,nz,ite_false]) (Event.mk.injEq .. |>.mpr ⟨H20.pc,H20.sp,rfl,rfl⟩)
    have rest := checkRow hg he ha count _ H20.follow ⟨u.mem,u.x3,u.x5,u.x6,u.x7,u.x8,u.x9,u.x10,u.x11,u.x13,u.x14,u.x15⟩ past
      (fun next t ht checked => ih (i+1) (by omega) t ht checked next)
    obtain ⟨f,walk,post⟩ := rest
    exact ⟨f,step20 _ _ (walk),post⟩
theorem run (e : Env) (m : Lantern.Reference.Memory) (a : Args)
    (hg : ¬(shape a).late = true) (he : Entry m a) (ha : admitted e m a) :
    Runs e m a e.state (trace e a) := by
  let s0 := e.state
  have H0 : Ready e a 0 s0 :=
    ⟨by simpa [s0,pcAt,ha.1.offset] using ha.2.pc,ha.2.running,
      ⟨ha.2.loaded,fun _ => rfl,fun _ h => h⟩,rfl,rfl,fun _ _ _ => rfl⟩
  have mem : s0.mem.read8 = m := funext ha.2.memory
  have x0 : get s0 0 = addr a.state := ha.2.argRegs 0 (by simp [argsList])

  have x3 : get s0 3 = addr a.out := ha.2.argRegs 3 (by simp [argsList])
  have hb := he.bounds
  have c0 : cursor a 0 ≤ cursor a a.count := by unfold cursor;omega
  have f0 : funds a 0 ≤ funds a a.count := by unfold funds;omega
  let s1 := (put s0 4 (addr (valRef (shape a)%65536))).advancePC
  obtain ⟨step0,H1⟩ := logicalStep ha (s := s0) H0 4 (addr (valRef (shape a)%65536))
    (by decide) (by unfold lengthOf;rw [ite_eq_right hg];decide) (movZ 4 (valRef (shape a) % 65536)) (by unfold instruction;rw [ite_eq_right hg];rfl) (by
      have h : ∀ p, e.prog.evalInst (movZ 4 (valRef p % 65536)) s0 =
          (put s0 4 (addr (valRef p%65536))).advancePC := by intro p;cases p <;> rfl
      exact h (shape a))
    (Event.mk.injEq .. |>.mpr ⟨H0.pc,H0.sp,rfl,rfl⟩) rfl rfl
  let s2 := (put s1 4 (addr (valRef (shape a)))).advancePC
  obtain ⟨step1,H2⟩ := logicalStep ha (s := s1) H1 4 (addr (valRef (shape a)))
    (by decide) (by unfold lengthOf;rw [ite_eq_right hg];decide) (.moveWide .W64 .MOVK (r 4) (BitVec.ofNat 16 (valRef (shape a) / 65536)) 16) (by unfold instruction;rw [ite_eq_right hg];rfl) (by
      have v : ∀ p, e.prog.evalInst (.moveWide .W64 .MOVK (r 4) (BitVec.ofNat 16 (valRef p / 65536)) 16) s1 =
          (put s1 4 ((get s1 4 &&& ~~~(65535#64 <<< 16)) |||
            ((BitVec.ofNat 16 (valRef p / 65536)).zeroExtend 64 <<< 16))).advancePC := by
        intro p
        simp only [Program.evalInst,execInstWithSvc,execMoveWide,State.readReg,State.writeReg]
      rw [v,show get s1 4 = addr (valRef (shape a)%65536) from rfl]
      cases shape a <;> rfl)
    (Event.mk.injEq .. |>.mpr ⟨H1.pc,H1.sp,rfl,rfl⟩) rfl rfl
  let s3 := (put s2 4 (addr (headAt a))).advancePC
  obtain ⟨step2,H3⟩ := logicalStep ha (s := s2) H2 4 (addr (headAt a))
    (by decide) (by unfold lengthOf;rw [ite_eq_right hg];decide) (regOp .ADD (r 4) (r 0) (r 4)) (by unfold instruction;rw [ite_eq_right hg];rfl) (by
      rw [addRegStep,show get s2 0 = addr a.state from x0,
        show get s2 4 = addr (valRef (shape a)) from rfl,← BitVec.ofNat_add]
      rfl)
    (Event.mk.injEq .. |>.mpr ⟨H2.pc,H2.sp,rfl,rfl⟩) rfl rfl
  obtain ⟨step3,H4⟩ := readStep ha (s := s3) H3 5 4 0 (headAt a)
    (by decide) (by unfold lengthOf;rw [ite_eq_right hg];decide) (by unfold instruction;rw [ite_eq_right hg];rfl) (by have x4 : get s3 4 = addr (headAt a) := rfl;rw [x4,← BitVec.ofNat_add] <;> rfl) (fun j hj => (by change Readable a _;rw [← BitVec.ofNat_add];unfold Readable Within;rw [BitVec.toNat_ofNat,Nat.mod_eq_of_lt (by omega)];omega))
  have val3 : u64At s3.mem.read8 (headAt a) = a.vals := by
    change u64At s0.mem.read8 _ = _;rw [mem,he.valsEq]
  rw [val3] at step3 H4
  let s4 := (put s3 5 (addr (a.vals))).advancePC
  let s5 := (put s4 5 (addr (cursor a 0))).advancePC
  obtain ⟨step4,H5⟩ := logicalStep ha (s := s4) H4 5 (addr (cursor a 0))
    (by decide) (by unfold lengthOf;rw [ite_eq_right hg];decide) (regOp .ADD (r 5) (r 0) (r 5)) (by unfold instruction;rw [ite_eq_right hg];rfl) (by
      rw [addRegStep,show get s4 0 = addr a.state from x0,
        show get s4 5 = addr (a.vals) from rfl,← BitVec.ofNat_add]
      rfl)
    (Event.mk.injEq .. |>.mpr ⟨H4.pc,H4.sp,rfl,rfl⟩) rfl rfl
  obtain ⟨step5,H6⟩ := readStep ha (s := s5) H5 6 4 16 (headAt a+16)
    (by decide) (by unfold lengthOf;rw [ite_eq_right hg];decide) (by unfold instruction;rw [ite_eq_right hg];rfl) (by have x4 : get s5 4 = addr (headAt a) := rfl;rw [x4,← BitVec.ofNat_add] <;> rfl) (fun j hj => (by change Readable a _;rw [← BitVec.ofNat_add];unfold Readable Within;rw [BitVec.toNat_ofNat,Nat.mod_eq_of_lt (by omega)];omega))
  have val5 : u64At s5.mem.read8 (headAt a+16) = a.bals := by
    change u64At s0.mem.read8 _ = _;rw [mem,he.balsEq]
  rw [val5] at step5 H6
  let s6 := (put s5 6 (addr (a.bals))).advancePC
  let s7 := (put s6 6 (addr (funds a 0))).advancePC
  obtain ⟨step6,H7⟩ := logicalStep ha (s := s6) H6 6 (addr (funds a 0))
    (by decide) (by unfold lengthOf;rw [ite_eq_right hg];decide) (regOp .ADD (r 6) (r 0) (r 6)) (by unfold instruction;rw [ite_eq_right hg];rfl) (by
      rw [addRegStep,show get s6 0 = addr a.state from x0,
        show get s6 6 = addr (a.bals) from rfl,← BitVec.ofNat_add]
      rfl)
    (Event.mk.injEq .. |>.mpr ⟨H6.pc,H6.sp,rfl,rfl⟩) rfl rfl
  obtain ⟨step7,H8⟩ := readStep ha (s := s7) H7 7 4 8 (headAt a+8)
    (by decide) (by unfold lengthOf;rw [ite_eq_right hg];decide) (by unfold instruction;rw [ite_eq_right hg];rfl) (by have x4 : get s7 4 = addr (headAt a) := rfl;rw [x4,← BitVec.ofNat_add] <;> rfl) (fun j hj => (by change Readable a _;rw [← BitVec.ofNat_add];unfold Readable Within;rw [BitVec.toNat_ofNat,Nat.mod_eq_of_lt (by omega)];omega))
  have val7 : u64At s7.mem.read8 (headAt a+8) = a.count := by
    change u64At s0.mem.read8 _ = _;rw [mem,he.countEq]
  rw [val7] at step7 H8
  let s8 := (put s7 7 (addr (a.count))).advancePC
  let s9 := (put s8 8 (addr 45696)).advancePC
  obtain ⟨step8,H9⟩ := logicalStep ha (s := s8) H8 8 (addr 45696)
    (by decide) (by unfold lengthOf;rw [ite_eq_right hg];decide) (.moveWide .W64 .MOVZ (r 8) 45696 0) (by unfold instruction;rw [ite_eq_right hg];rfl) (rfl)
    (Event.mk.injEq .. |>.mpr ⟨H8.pc,H8.sp,rfl,rfl⟩) rfl rfl
  let s10 := (put s9 8 (addr 250000000)).advancePC
  obtain ⟨step9,H10⟩ := logicalStep ha (s := s9) H9 8 (addr 250000000)
    (by decide) (by unfold lengthOf;rw [ite_eq_right hg];decide) (.moveWide .W64 .MOVK (r 8) 3814 16) (by unfold instruction;rw [ite_eq_right hg];rfl) (by
      simp only [Program.evalInst,execInstWithSvc,execMoveWide,State.readReg,State.writeReg]
      rw [show s9.readReg64 (r 8) = addr 45696 from rfl]
      rfl)
    (Event.mk.injEq .. |>.mpr ⟨H9.pc,H9.sp,rfl,rfl⟩) rfl rfl
  let s11 := (put s10 9 (addr 31872)).advancePC
  obtain ⟨step10,H11⟩ := logicalStep ha (s := s10) H10 9 (addr 31872)
    (by decide) (by unfold lengthOf;rw [ite_eq_right hg];decide) (.moveWide .W64 .MOVZ (r 9) 31872 0) (by unfold instruction;rw [ite_eq_right hg];rfl) (rfl)
    (Event.mk.injEq .. |>.mpr ⟨H10.pc,H10.sp,rfl,rfl⟩) rfl rfl
  let s12 := (put s11 9 (addr 1250000000)).advancePC
  obtain ⟨step11,H12⟩ := logicalStep ha (s := s11) H11 9 (addr 1250000000)
    (by decide) (by unfold lengthOf;rw [ite_eq_right hg];decide) (.moveWide .W64 .MOVK (r 9) 19073 16) (by unfold instruction;rw [ite_eq_right hg];rfl) (by
      simp only [Program.evalInst,execInstWithSvc,execMoveWide,State.readReg,State.writeReg]
      rw [show s11.readReg64 (r 9) = addr 31872 from rfl]
      rfl)
    (Event.mk.injEq .. |>.mpr ⟨H11.pc,H11.sp,rfl,rfl⟩) rfl rfl
  let s13 := (put s12 10 (addr 51712)).advancePC
  obtain ⟨step12,H13⟩ := logicalStep ha (s := s12) H12 10 (addr 51712)
    (by decide) (by unfold lengthOf;rw [ite_eq_right hg];decide) (.moveWide .W64 .MOVZ (r 10) 51712 0) (by unfold instruction;rw [ite_eq_right hg];rfl) (rfl)
    (Event.mk.injEq .. |>.mpr ⟨H12.pc,H12.sp,rfl,rfl⟩) rfl rfl
  let s14 := (put s13 10 (addr 1000000000)).advancePC
  obtain ⟨step13,H14⟩ := logicalStep ha (s := s13) H13 10 (addr 1000000000)
    (by decide) (by unfold lengthOf;rw [ite_eq_right hg];decide) (.moveWide .W64 .MOVK (r 10) 15258 16) (by unfold instruction;rw [ite_eq_right hg];rfl) (by
      simp only [Program.evalInst,execInstWithSvc,execMoveWide,State.readReg,State.writeReg]
      rw [show s13.readReg64 (r 10) = addr 51712 from rfl]
      rfl)
    (Event.mk.injEq .. |>.mpr ⟨H13.pc,H13.sp,rfl,rfl⟩) rfl rfl
  let s15 := (put s14 11 (addr 16384)).advancePC
  obtain ⟨step14,H15⟩ := logicalStep ha (s := s14) H14 11 (addr 16384)
    (by decide) (by unfold lengthOf;rw [ite_eq_right hg];decide) (.moveWide .W64 .MOVZ (r 11) 16384 0) (by unfold instruction;rw [ite_eq_right hg];rfl) (rfl)
    (Event.mk.injEq .. |>.mpr ⟨H14.pc,H14.sp,rfl,rfl⟩) rfl rfl
  let s16 := (put s15 11 (addr 1935228928)).advancePC
  obtain ⟨step15,H16⟩ := logicalStep ha (s := s15) H15 11 (addr 1935228928)
    (by decide) (by unfold lengthOf;rw [ite_eq_right hg];decide) (.moveWide .W64 .MOVK (r 11) 29529 16) (by unfold instruction;rw [ite_eq_right hg];rfl) (by
      simp only [Program.evalInst,execInstWithSvc,execMoveWide,State.readReg,State.writeReg]
      rw [show s15.readReg64 (r 11) = addr 16384 from rfl]
      rfl)
    (Event.mk.injEq .. |>.mpr ⟨H15.pc,H15.sp,rfl,rfl⟩) rfl rfl
  let s17 := (put s16 11 (addr 32000000000)).advancePC
  obtain ⟨step16,H17⟩ := logicalStep ha (s := s16) H16 11 (addr 32000000000)
    (by decide) (by unfold lengthOf;rw [ite_eq_right hg];decide) (.moveWide .W64 .MOVK (r 11) 7 32) (by unfold instruction;rw [ite_eq_right hg];rfl) (by
      simp only [Program.evalInst,execInstWithSvc,execMoveWide,State.readReg,State.writeReg]
      rw [show s16.readReg64 (r 11) = addr 1935228928 from rfl]
      rfl)
    (Event.mk.injEq .. |>.mpr ⟨H16.pc,H16.sp,rfl,rfl⟩) rfl rfl
  let s18 := (put s17 13 (addr (cursor a 0))).advancePC
  obtain ⟨step17,H18⟩ := logicalStep ha (s := s17) H17 13 (addr (cursor a 0))
    (by decide) (by unfold lengthOf;rw [ite_eq_right hg];decide) (.logicalShift .W64 .ORR (r 13) .xzr (r 5) .LSL 0) (by unfold instruction;rw [ite_eq_right hg];rfl) (by change (put s17 13 (0#64 ||| (get s17 5 <<< 0))).advancePC = _;simp only [BitVec.shiftLeft_zero,BitVec.zero_or];rfl)
    (Event.mk.injEq .. |>.mpr ⟨H17.pc,H17.sp,rfl,rfl⟩) rfl rfl
  let s19 := (put s18 14 (addr (funds a 0))).advancePC
  obtain ⟨step18,H19⟩ := logicalStep ha (s := s18) H18 14 (addr (funds a 0))
    (by decide) (by unfold lengthOf;rw [ite_eq_right hg];decide) (.logicalShift .W64 .ORR (r 14) .xzr (r 6) .LSL 0) (by unfold instruction;rw [ite_eq_right hg];rfl) (by change (put s18 14 (0#64 ||| (get s18 6 <<< 0))).advancePC = _;simp only [BitVec.shiftLeft_zero,BitVec.zero_or];rfl)
    (Event.mk.injEq .. |>.mpr ⟨H18.pc,H18.sp,rfl,rfl⟩) rfl rfl
  let s20 := (put s19 15 (addr (a.count))).advancePC
  obtain ⟨step19,H20⟩ := logicalStep ha (s := s19) H19 15 (addr (a.count))
    (by decide) (by unfold lengthOf;rw [ite_eq_right hg];decide) (.logicalShift .W64 .ORR (r 15) .xzr (r 7) .LSL 0) (by unfold instruction;rw [ite_eq_right hg];rfl) (by change (put s19 15 (0#64 ||| (get s19 7 <<< 0))).advancePC = _;simp only [BitVec.shiftLeft_zero,BitVec.zero_or];rfl)
    (Event.mk.injEq .. |>.mpr ⟨H19.pc,H19.sp,rfl,rfl⟩) rfl rfl
  have rest := checkLoop hg he ha a.count 0 (by omega) s20 H20
    ⟨mem,x3,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl⟩ (by intro i hi;omega)
  obtain ⟨f,walk,post⟩ := rest
  exact ⟨f,step0 _ _ (step1 _ _ (step2 _ _ (step3 _ _ (step4 _ _ (step5 _ _ (step6 _ _ (step7 _ _ (step8 _ _ (step9 _ _ (step10 _ _ (step11 _ _ (step12 _ _ (step13 _ _ (step14 _ _ (step15 _ _ (step16 _ _ (step17 _ _ (step18 _ _ (step19 _ _ (walk)))))))))))))))))))),post⟩
end PreFork
namespace PostFork
private theorem finish66 {e : Env} {a : Args} {m : Lantern.Reference.Memory}
    (hg : (shape a).late = true) (ha : admitted e m a) (b : State) (h : Ready e a 66 b)
    (ok : Post m a 0 b.mem.read8) : Runs e m a b [quiet e 66, quiet e 67] := by
  have pc := h.pc
  have loaded : e.prog.CodeLoaded b.mem := h.mem.loaded
  let d := (put b 0 0).advancePC
  let f := d.setPC (ret e)
  have pd : d.pc = pcAt e 67 := advancePcAt (s := put b 0 0) pc
  have saved (k : Nat) (lo : 18 ≤ k) (up : k ≤ 30) : get d k = get e.state k := by
    have same : get b k = get b k := rfl
    simp only [d,getNext,getPutOther _ _ _ _ (apartReg lo up (by decide : 0 < 18)),same]
    exact h.saved k lo up
  have last : e.prog.evalInst retInst d = f := by
    rw [retStep,saved 30 (by decide) (by decide)]
    rfl
  have fetched := fetch (s := d) (i := ⟨67,by unfold lengthOf;rw [ite_eq_left hg];decide⟩) ha.1 loaded pd
  rw [show instruction (shape a) 67 = retInst by unfold instruction;rw [ite_eq_left hg];rfl] at fetched
  have done := DWalk.last (s := d) (prog := e.prog) (mkEv := e.mkEvent) h.running
    fetched (by rfl) (by rw [last]; exact h.running)
  have obs : e.mkEvent retInst d = quiet e 67 := by
    rw [ha.1.mkEvent]
    exact Event.mk.injEq .. |>.mpr ⟨pd,h.sp,rfl,rfl⟩
  rw [last,obs] at done

  have third : Fragment e b d (quiet e 66) :=
    single ha.1 loaded h.running pc (by unfold lengthOf;rw [ite_eq_left hg];decide) (movZ 0 0)
      (by unfold instruction;rw [ite_eq_left hg];rfl) rfl rfl
      (movZStep e.prog b 0 0) (Event.mk.injEq .. |>.mpr ⟨pc,h.sp,rfl,rfl⟩)
  refine ⟨f,third _ _ done,⟨⟨⟨rfl,h.sp,?_,?_⟩,h.fp⟩,h.running,?_,?_⟩,?_⟩
  · intro j lo up
    exact saved j (by omega) (by omega)
  · exact saved 18 (by decide) (by decide)
  · exact h.mem.perm
  · exact h.mem.lazyOk
  · simp only [f,d,getPc,getNext,getPutSame _ 0 _ (by decide)]
    exact ok

private theorem finish70 {e : Env} {a : Args} {m : Lantern.Reference.Memory}
    (hg : (shape a).late = true) (ha : admitted e m a) (b : State) (h : Ready e a 70 b)
    (ok : Post m a 0 b.mem.read8) : Runs e m a b [quiet e 70, quiet e 71] := by
  have pc := h.pc
  have loaded : e.prog.CodeLoaded b.mem := h.mem.loaded
  let d := (put b 0 0).advancePC
  let f := d.setPC (ret e)
  have pd : d.pc = pcAt e 71 := advancePcAt (s := put b 0 0) pc
  have saved (k : Nat) (lo : 18 ≤ k) (up : k ≤ 30) : get d k = get e.state k := by
    have same : get b k = get b k := rfl
    simp only [d,getNext,getPutOther _ _ _ _ (apartReg lo up (by decide : 0 < 18)),same]
    exact h.saved k lo up
  have last : e.prog.evalInst retInst d = f := by
    rw [retStep,saved 30 (by decide) (by decide)]
    rfl
  have fetched := fetch (s := d) (i := ⟨71,by unfold lengthOf;rw [ite_eq_left hg];decide⟩) ha.1 loaded pd
  rw [show instruction (shape a) 71 = retInst by unfold instruction;rw [ite_eq_left hg];rfl] at fetched
  have done := DWalk.last (s := d) (prog := e.prog) (mkEv := e.mkEvent) h.running
    fetched (by rfl) (by rw [last]; exact h.running)
  have obs : e.mkEvent retInst d = quiet e 71 := by
    rw [ha.1.mkEvent]
    exact Event.mk.injEq .. |>.mpr ⟨pd,h.sp,rfl,rfl⟩
  rw [last,obs] at done

  have third : Fragment e b d (quiet e 70) :=
    single ha.1 loaded h.running pc (by unfold lengthOf;rw [ite_eq_left hg];decide) (movZ 0 0)
      (by unfold instruction;rw [ite_eq_left hg];rfl) rfl rfl
      (movZStep e.prog b 0 0) (Event.mk.injEq .. |>.mpr ⟨pc,h.sp,rfl,rfl⟩)
  refine ⟨f,third _ _ done,⟨⟨⟨rfl,h.sp,?_,?_⟩,h.fp⟩,h.running,?_,?_⟩,?_⟩
  · intro j lo up
    exact saved j (by omega) (by omega)
  · exact saved 18 (by decide) (by decide)
  · exact h.mem.perm
  · exact h.mem.lazyOk
  · simp only [f,d,getPc,getNext,getPutSame _ 0 _ (by decide)]
    exact ok

def stop (e : Env) (a : Args) := quiet e 68 :: writeLog e 69 (a.out) :: quiet e 70 :: quiet e 71 :: []
def success (e : Env) (a : Args) := quiet e 64 :: writeLog e 65 (a.out) :: quiet e 66 :: quiet e 67 :: []
def writeBack (e : Env) (a : Args) (i : Nat) (tail : List Event) :=
  quiet e 56 :: quiet e 57 ::
  if cap a i < a.bal i - a.bal i % 1000000000 then quiet e 58 :: writeLog e 59 (cell a i) :: tail
  else writeLog e 59 (cell a i) :: tail
def changeLog (e : Env) (a : Args) (i : Nat) (tail : List Event) :=
  quiet e 47 :: quiet e 48 :: quiet e 49 :: readLog e 50 (cursor a i+48) :: quiet e 51 :: quiet e 52 :: quiet e 53 :: quiet e 54 ::
  if a.cred i = 2 then quiet e 55 :: writeBack e a i tail else writeBack e a i tail
def payLog (e : Env) (a : Args) (i : Nat) : Nat → List Event
  | 0 => quiet e 38 :: success e a
  | n+1 =>
    let tail := quiet e 60 :: quiet e 61 :: quiet e 62 :: quiet e 63 :: payLog e a (i+1) n
    quiet e 38 :: readLog e 39 (funds a i) :: readLog e 40 (cell a i) :: quiet e 41 :: quiet e 42 :: quiet e 43 ::
      if a.bal i + 250000000 < a.eff i then changeLog e a i tail
      else quiet e 44 :: quiet e 45 :: quiet e 46 ::
        if a.eff i + 1250000000 < a.bal i then changeLog e a i tail else tail
def checkLog (e : Env) (a : Args) (i : Nat) : Nat → List Event
  | 0 => quiet e 23 :: payLog e a 0 a.count
  | n+1 =>
    let tail := quiet e 34 :: quiet e 35 :: quiet e 36 :: quiet e 37 :: checkLog e a (i+1) n
    quiet e 23 :: readLog e 24 (funds a i) :: readLog e 25 (cell a i) :: quiet e 26 :: quiet e 27 :: quiet e 28 ::
      if a.bal i + 250000000 < 2^64 then
        if a.bal i + 250000000 < a.eff i then quiet e 29 :: quiet e 30 :: tail
        else quiet e 29 :: quiet e 30 :: quiet e 31 :: quiet e 32 :: quiet e 33 :: if a.eff i + 1250000000 < 2^64 then tail else stop e a
      else stop e a
def trace (e : Env) (a : Args) := quiet e 0 :: quiet e 1 :: quiet e 2 :: readLog e 3 (headAt a) :: quiet e 4 :: readLog e 5 (headAt a+16) :: quiet e 6 :: readLog e 7 (headAt a+8) :: quiet e 8 :: quiet e 9 :: quiet e 10 :: quiet e 11 :: quiet e 12 :: quiet e 13 :: quiet e 14 :: quiet e 15 :: quiet e 16 :: quiet e 17 :: quiet e 18 :: quiet e 19 :: quiet e 20 :: quiet e 21 :: quiet e 22 :: checkLog e a 0 a.count

theorem safeTrace (e : Env) (m : Lantern.Reference.Memory) (a : Args) (he : Entry m a) :
    Safe e a (trace e a) (stepBound m a) := by
  have nil : Safe e a [] 0 := ⟨by simp,rfl,by simp,by simp⟩
  have hb := he.bounds
  have c0 : cursor a 0 ≤ cursor a a.count := by unfold cursor;omega
  have f0 : funds a 0 ≤ funds a a.count := by unfold funds;omega
  have done : Safe e a (success e a) 4 := ((((nil.skip 67).skip 66).io 65 true (a.out) 8 (fun j hj => (by left;rw [← BitVec.ofNat_add];unfold Within;rw [BitVec.toNat_ofNat,Nat.mod_eq_of_lt (by omega)];omega))).skip 64)
  have err : Safe e a (stop e a) 4 := ((((nil.skip 71).skip 70).io 69 true (a.out) 8 (fun j hj => (by left;rw [← BitVec.ofNat_add];unfold Within;rw [BitVec.toNat_ofNat,Nat.mod_eq_of_lt (by omega)];omega))).skip 68)
  have calcSafe (i : Nat) (hi : i < a.count) (tail : List Event) (k : Nat) (h : Safe e a tail k) :
      Safe e a (changeLog e a i tail) (k+13) := by
    have hr := he.row hi
    have st := (h.io 59 true (cell a i) 8 (fun j hj => (by right;refine ⟨i,hi,?_⟩;rw [← BitVec.ofNat_add];unfold Within cell;rw [BitVec.toNat_ofNat,Nat.mod_eq_of_lt (by omega)];omega)))
    have wr : Safe e a (writeBack e a i tail) (k+4) := by
      unfold writeBack
      split
      · exact (((st.skip 58).skip 57).skip 56)
      · exact ((st.skip 57).skip 56).raise (by omega)
    unfold changeLog
    split
    · exact (((((((((wr.skip 55).skip 54).skip 53).skip 52).skip 51).io 50 false (cursor a i+48) 8 (fun j hj => (by change Readable a _;rw [← BitVec.ofNat_add];unfold Readable Within;rw [BitVec.toNat_ofNat,Nat.mod_eq_of_lt (by omega)];omega))).skip 49).skip 48).skip 47)
    · exact ((((((((wr.skip 54).skip 53).skip 52).skip 51).io 50 false (cursor a i+48) 8 (fun j hj => (by change Readable a _;rw [← BitVec.ofNat_add];unfold Readable Within;rw [BitVec.toNat_ofNat,Nat.mod_eq_of_lt (by omega)];omega))).skip 49).skip 48).skip 47).raise (by omega)
  have pay (n i : Nat) (ct : i+n = a.count) : Safe e a (payLog e a i n) (5+26*n) := by
    induction n generalizing i with
    | zero => exact done.skip 38
    | succ n ih =>
      have hi : i < a.count := by omega
      have hr := he.row hi
      have tail := (((((ih (i+1) (by omega)).skip 63).skip 62).skip 61).skip 60)
      have step := calcSafe i hi _ _ tail
      rw [payLog]
      split
      · exact ((((((step.skip 43).skip 42).skip 41).io 40 false (cell a i) 8 (fun j hj => (by change Readable a _;rw [← BitVec.ofNat_add];unfold Readable Within;unfold cell;rw [BitVec.toNat_ofNat,Nat.mod_eq_of_lt (by omega)];omega))).io 39 false (funds a i) 8 (fun j hj => (by change Readable a _;rw [← BitVec.ofNat_add];unfold Readable Within;rw [BitVec.toNat_ofNat,Nat.mod_eq_of_lt (by omega)];omega))).skip 38).raise (by omega)
      · split
        · exact (((((((((step.skip 46).skip 45).skip 44).skip 43).skip 42).skip 41).io 40 false (cell a i) 8 (fun j hj => (by change Readable a _;rw [← BitVec.ofNat_add];unfold Readable Within;unfold cell;rw [BitVec.toNat_ofNat,Nat.mod_eq_of_lt (by omega)];omega))).io 39 false (funds a i) 8 (fun j hj => (by change Readable a _;rw [← BitVec.ofNat_add];unfold Readable Within;rw [BitVec.toNat_ofNat,Nat.mod_eq_of_lt (by omega)];omega))).skip 38).raise (by omega)
        · exact (((((((((tail.skip 46).skip 45).skip 44).skip 43).skip 42).skip 41).io 40 false (cell a i) 8 (fun j hj => (by change Readable a _;rw [← BitVec.ofNat_add];unfold Readable Within;unfold cell;rw [BitVec.toNat_ofNat,Nat.mod_eq_of_lt (by omega)];omega))).io 39 false (funds a i) 8 (fun j hj => (by change Readable a _;rw [← BitVec.ofNat_add];unfold Readable Within;rw [BitVec.toNat_ofNat,Nat.mod_eq_of_lt (by omega)];omega))).skip 38).raise (by omega)
  have check (n i : Nat) (ct : i+n = a.count) :
      Safe e a (checkLog e a i n) (6+26*a.count+15*n) := by
    induction n generalizing i with
    | zero => exact ((pay a.count 0 (by omega)).skip 23).raise (by omega)
    | succ n ih =>
      have hi : i < a.count := by omega
      have hr := he.row hi
      have tail := (((((ih (i+1) (by omega)).skip 37).skip 36).skip 35).skip 34)
      rw [checkLog]
      split
      · split
        · exact ((((((((tail.skip 30).skip 29).skip 28).skip 27).skip 26).io 25 false (cell a i) 8 (fun j hj => (by change Readable a _;rw [← BitVec.ofNat_add];unfold Readable Within;unfold cell;rw [BitVec.toNat_ofNat,Nat.mod_eq_of_lt (by omega)];omega))).io 24 false (funds a i) 8 (fun j hj => (by change Readable a _;rw [← BitVec.ofNat_add];unfold Readable Within;rw [BitVec.toNat_ofNat,Nat.mod_eq_of_lt (by omega)];omega))).skip 23).raise (by omega)
        · split
          · exact (((((((((((tail.skip 33).skip 32).skip 31).skip 30).skip 29).skip 28).skip 27).skip 26).io 25 false (cell a i) 8 (fun j hj => (by change Readable a _;rw [← BitVec.ofNat_add];unfold Readable Within;unfold cell;rw [BitVec.toNat_ofNat,Nat.mod_eq_of_lt (by omega)];omega))).io 24 false (funds a i) 8 (fun j hj => (by change Readable a _;rw [← BitVec.ofNat_add];unfold Readable Within;rw [BitVec.toNat_ofNat,Nat.mod_eq_of_lt (by omega)];omega))).skip 23).raise (by omega)
          · exact (((((((((((err.skip 33).skip 32).skip 31).skip 30).skip 29).skip 28).skip 27).skip 26).io 25 false (cell a i) 8 (fun j hj => (by change Readable a _;rw [← BitVec.ofNat_add];unfold Readable Within;unfold cell;rw [BitVec.toNat_ofNat,Nat.mod_eq_of_lt (by omega)];omega))).io 24 false (funds a i) 8 (fun j hj => (by change Readable a _;rw [← BitVec.ofNat_add];unfold Readable Within;rw [BitVec.toNat_ofNat,Nat.mod_eq_of_lt (by omega)];omega))).skip 23).raise (by omega)
      · exact ((((((err.skip 28).skip 27).skip 26).io 25 false (cell a i) 8 (fun j hj => (by change Readable a _;rw [← BitVec.ofNat_add];unfold Readable Within;unfold cell;rw [BitVec.toNat_ofNat,Nat.mod_eq_of_lt (by omega)];omega))).io 24 false (funds a i) 8 (fun j hj => (by change Readable a _;rw [← BitVec.ofNat_add];unfold Readable Within;rw [BitVec.toNat_ofNat,Nat.mod_eq_of_lt (by omega)];omega))).skip 23).raise (by omega)
  have path := check a.count 0 (by omega)
  unfold stepBound trace
  exact (((((((((((((((((((((((path.skip 22).skip 21).skip 20).skip 19).skip 18).skip 17).skip 16).skip 15).skip 14).skip 13).skip 12).skip 11).skip 10).skip 9).skip 8).io 7 false (headAt a+8) 8 (fun j hj => (by change Readable a _;rw [← BitVec.ofNat_add];unfold Readable Within;rw [BitVec.toNat_ofNat,Nat.mod_eq_of_lt (by omega)];omega))).skip 6).io 5 false (headAt a+16) 8 (fun j hj => (by change Readable a _;rw [← BitVec.ofNat_add];unfold Readable Within;rw [BitVec.toNat_ofNat,Nat.mod_eq_of_lt (by omega)];omega))).skip 4).io 3 false (headAt a) 8 (fun j hj => (by change Readable a _;rw [← BitVec.ofNat_add];unfold Readable Within;rw [BitVec.toNat_ofNat,Nat.mod_eq_of_lt (by omega)];omega))).skip 2).skip 1).skip 0).raise (by omega)

theorem same {e₁ e₂ : Env} (hp : SamePublic e₁ e₂) (a : Args) : trace e₁ a = trace e₂ a := by
  have p (n i : Nat) : payLog e₁ a i n = payLog e₂ a i n := by
    induction n generalizing i with
    | zero => simp only [payLog,success,quiet,writeLog,pcAt,hp.1,hp.2.2.2.2.2.1]
    | succ n ih =>
      rw [payLog,payLog,ih]
      simp only [changeLog,writeBack,quiet,readLog,writeLog,pcAt,hp.1,hp.2.2.2.2.2.1]
  have chk (n i : Nat) : checkLog e₁ a i n = checkLog e₂ a i n := by
    induction n generalizing i with
    | zero => simp only [checkLog,p,quiet,pcAt,hp.1,hp.2.2.2.2.2.1]
    | succ n ih =>
      rw [checkLog,checkLog,ih]
      simp only [stop,quiet,readLog,writeLog,pcAt,hp.1,hp.2.2.2.2.2.1]
  simp only [trace,chk,quiet,readLog,pcAt,hp.1,hp.2.2.2.2.2.1]

private structure Paying (m : Lantern.Reference.Memory) (a : Args) (i n : Nat) (s : State) : Prop where
  paid : Applied m a i s.mem.read8
  x3 : get s 3 = addr (a.out)
  x5 : get s 5 = addr (cursor a i)
  x6 : get s 6 = addr (funds a i)
  x7 : get s 7 = addr (n)
  x8 : get s 8 = addr (250000000)
  x9 : get s 9 = addr (1250000000)
  x10 : get s 10 = addr (1000000000)
  x11 : get s 11 = addr (32000000000)
  x12 : get s 12 = addr (2048000000000)
private structure Checking (m : Lantern.Reference.Memory) (a : Args) (i n : Nat) (s : State) : Prop where
  mem : s.mem.read8 = m
  x3 : get s 3 = addr (a.out)
  x5 : get s 5 = addr (cursor a 0)
  x6 : get s 6 = addr (funds a 0)
  x7 : get s 7 = addr (a.count)
  x8 : get s 8 = addr (250000000)
  x9 : get s 9 = addr (1250000000)
  x10 : get s 10 = addr (1000000000)
  x11 : get s 11 = addr (32000000000)
  x12 : get s 12 = addr (2048000000000)
  x13 : get s 13 = addr (cursor a i)
  x14 : get s 14 = addr (funds a i)
  x15 : get s 15 = addr (n)

private theorem endsuccess {e : Env} {a : Args} {m : Lantern.Reference.Memory}
    (hg : (shape a).late = true) (he : Entry m a) (ha : admitted e m a) (s64 : State)
    (H64 : Ready e a 64 s64) (dst : get s64 3 = addr a.out) (ok : allValid a) (h : Applied m a a.count s64.mem.read8) :
    Runs e m a s64 (success e a) := by
  let s65 := (put s64 1 (0)).advancePC
  obtain ⟨step64,H65⟩ := logicalStep ha (s := s64) H64 1 (0)
    (by decide) (by unfold lengthOf;rw [ite_eq_left hg];decide) (movZ 1 0) (by unfold instruction;rw [ite_eq_left hg];rfl) (movZStep e.prog s64 1 0)
    (Event.mk.injEq .. |>.mpr ⟨H64.pc,H64.sp,rfl,rfl⟩) rfl rfl
  obtain ⟨s66,step65,H66,wr,_⟩ := storeNext ha H65 (r 1) 3 0 a.out 0 (by unfold lengthOf;rw [ite_eq_left hg];decide) (by unfold instruction;rw [ite_eq_left hg];rfl)
    (by change get s64 3 + addr 0 = _;rw [dst,← BitVec.ofNat_add,Nat.add_zero]) rfl (by decide) he.outFit (fun _ w => .inl w)
  have rest := finish66 hg ha _ H66 (h.finish he ok wr)
  obtain ⟨f,walk,post⟩ := rest
  exact ⟨f,step64 _ _ (step65 _ _ (walk)),post⟩

private theorem endstop {e : Env} {a : Args} {m : Lantern.Reference.Memory}
    (hg : (shape a).late = true) (he : Entry m a) (ha : admitted e m a) (s68 : State)
    (H68 : Ready e a 68 s68) (dst : get s68 3 = addr a.out) (no : ¬allValid a) (mem : s68.mem.read8 = m) :
    Runs e m a s68 (stop e a) := by
  let s69 := (put s68 1 (4)).advancePC
  obtain ⟨step68,H69⟩ := logicalStep ha (s := s68) H68 1 (4)
    (by decide) (by unfold lengthOf;rw [ite_eq_left hg];decide) (movZ 1 4) (by unfold instruction;rw [ite_eq_left hg];rfl) (movZStep e.prog s68 1 4)
    (Event.mk.injEq .. |>.mpr ⟨H68.pc,H68.sp,rfl,rfl⟩) rfl rfl
  obtain ⟨s70,step69,H70,wr,_⟩ := storeNext ha H69 (r 1) 3 0 a.out 4 (by unfold lengthOf;rw [ite_eq_left hg];decide) (by unfold instruction;rw [ite_eq_left hg];rfl)
    (by change get s68 3 + addr 0 = _;rw [dst,← BitVec.ofNat_add,Nat.add_zero]) rfl (by decide) he.outFit (fun _ w => .inl w)
  have h : s69.mem.read8 = m := mem
  rw [h] at wr
  unfold allValid validThrough at no
  obtain ⟨i,bad⟩ := Classical.not_forall.mp no
  have hi : i < a.count := Classical.byContradiction (fun n => bad (fun h => False.elim (n h)))
  have ok := finishError hi (fun hs => bad (fun _ => hs)) wr
  have rest := finish70 hg ha _ H70 ok
  obtain ⟨f,walk,post⟩ := rest
  exact ⟨f,step68 _ _ (step69 _ _ (walk)),post⟩

private theorem advanceCheck {e : Env} {a : Args} {m : Lantern.Reference.Memory}
    (hg : (shape a).late = true) (he : Entry m a) (ha : admitted e m a)
    {i n : Nat} (count : i+(n+1) = a.count)
    (s34 : State) (H34 : Ready e a 34 s34) (u : Checking m a i (n+1) s34)
    (ok : safe (a.bal i) (a.eff i)) (past : validThrough a i) (cont : validThrough a (i+1) → ∀ s, Ready e a 23 s → Checking m a (i+1) n s → Runs e m a s (checkLog e a (i+1) n)) :
    Runs e m a s34 ((quiet e 34 :: quiet e 35 :: quiet e 36 :: quiet e 37 :: checkLog e a (i+1) n)) := by
  have hi : i < a.count := by omega
  have hb := he.bounds
  have hr := he.row hi
  let s35 := (put s34 13 (addr (cursor a (i+1)))).advancePC
  obtain ⟨step34,H35⟩ := logicalStep ha (s := s34) H34 13 (addr (cursor a (i+1)))
    (by decide) (by unfold lengthOf;rw [ite_eq_left hg];decide) (immOp .ADD 13 13 128) (by unfold instruction;rw [ite_eq_left hg];rfl) (by
      change (put s34 13 (AddWithCarry64 (get s34 13) 128 false).1).advancePC = _
      rw [addWithCarry64_false_res,show get s34 13 = addr (cursor a i) from u.x13,
        show cursor a (i+1) = cursor a i+128 by unfold cursor;omega]
      unfold addr;rw [BitVec.ofNat_add];rfl)
    (Event.mk.injEq .. |>.mpr ⟨H34.pc,H34.sp,rfl,rfl⟩) rfl rfl
  let s36 := (put s35 14 (addr (funds a (i+1)))).advancePC
  obtain ⟨step35,H36⟩ := logicalStep ha (s := s35) H35 14 (addr (funds a (i+1)))
    (by decide) (by unfold lengthOf;rw [ite_eq_left hg];decide) (immOp .ADD 14 14 8) (by unfold instruction;rw [ite_eq_left hg];rfl) (by
      change (put s35 14 (AddWithCarry64 (get s35 14) 8 false).1).advancePC = _
      rw [addWithCarry64_false_res,show get s35 14 = addr (funds a i) from u.x14,
        show funds a (i+1) = funds a i+8 by unfold funds;omega]
      unfold addr;rw [BitVec.ofNat_add];rfl)
    (Event.mk.injEq .. |>.mpr ⟨H35.pc,H35.sp,rfl,rfl⟩) rfl rfl
  let s37 := (put s36 15 (addr n)).advancePC
  obtain ⟨step36,H37⟩ := logicalStep ha (s := s36) H36 15 (addr n)
    (by decide) (by unfold lengthOf;rw [ite_eq_left hg];decide) (immOp .SUB 15 15 1) (by unfold instruction;rw [ite_eq_left hg];rfl) (by
      change (put s36 15 (AddWithCarry64 (get s36 15) (~~~1) true).1).advancePC = _
      rw [subResult,show get s36 15 = addr (n+1) from u.x15];unfold addr;rw [BitVec.ofNat_add];simp [BitVec.add_sub_cancel])
    (Event.mk.injEq .. |>.mpr ⟨H36.pc,H36.sp,rfl,rfl⟩) rfl rfl
  have step37 : Fragment e s37 (s37.setPC (s37.pc+(-56))) (quiet e 37) :=
    single ha.1 H37.mem.loaded H37.running H37.pc (by unfold lengthOf;rw [ite_eq_left hg];decide)
      (.b (-56)) (by unfold instruction;rw [ite_eq_left hg];rfl) rfl rfl (by
        rfl) (Event.mk.injEq .. |>.mpr ⟨H37.pc,H37.sp,rfl,rfl⟩)
  have rest : Runs e m a (s37.setPC (s37.pc+(-56))) (checkLog e a (i+1) n) :=
    cont (checkedNext past ok) _ (H37.jump (-56) (by decide)) ⟨u.mem,u.x3,u.x5,u.x6,u.x7,u.x8,u.x9,u.x10,u.x11,u.x12,rfl,rfl,rfl⟩
  obtain ⟨f,walk,post⟩ := rest
  exact ⟨f,step34 _ _ (step35 _ _ (step36 _ _ (step37 _ _ (walk)))),post⟩

private theorem advance {e : Env} {a : Args} {m : Lantern.Reference.Memory}
    (hg : (shape a).late = true) (ha : admitted e m a) {i n : Nat}
    (s60 : State) (H60 : Ready e a 60 s60)
    (paid : Applied m a (i+1) s60.mem.read8)
    (x3 : get s60 3 = addr (a.out))
    (x5 : get s60 5 = addr (cursor a i))
    (x6 : get s60 6 = addr (funds a i))
    (x7 : get s60 7 = addr (n+1))
    (x8 : get s60 8 = addr (250000000))
    (x9 : get s60 9 = addr (1250000000))
    (x10 : get s60 10 = addr (1000000000))
    (x11 : get s60 11 = addr (32000000000))
    (x12 : get s60 12 = addr (2048000000000))
    (cont : ∀ s, Ready e a 38 s → Paying m a (i+1) n s → Runs e m a s (payLog e a (i+1) n)) : Runs e m a s60 (quiet e 60 :: quiet e 61 :: quiet e 62 :: quiet e 63 :: payLog e a (i+1) n) := by
  let s61 := (put s60 5 (addr (cursor a (i+1)))).advancePC
  obtain ⟨step60,H61⟩ := logicalStep ha (s := s60) H60 5 (addr (cursor a (i+1)))
    (by decide) (by unfold lengthOf;rw [ite_eq_left hg];decide) (immOp .ADD 5 5 128) (by unfold instruction;rw [ite_eq_left hg];rfl) (by
      change (put s60 5 (AddWithCarry64 (get s60 5) 128 false).1).advancePC = _
      rw [addWithCarry64_false_res,show get s60 5 = addr (cursor a i) from x5,
        show cursor a (i+1) = cursor a i+128 by unfold cursor;omega]
      unfold addr;rw [BitVec.ofNat_add];rfl)
    (Event.mk.injEq .. |>.mpr ⟨H60.pc,H60.sp,rfl,rfl⟩) rfl rfl
  let s62 := (put s61 6 (addr (funds a (i+1)))).advancePC
  obtain ⟨step61,H62⟩ := logicalStep ha (s := s61) H61 6 (addr (funds a (i+1)))
    (by decide) (by unfold lengthOf;rw [ite_eq_left hg];decide) (immOp .ADD 6 6 8) (by unfold instruction;rw [ite_eq_left hg];rfl) (by
      change (put s61 6 (AddWithCarry64 (get s61 6) 8 false).1).advancePC = _
      rw [addWithCarry64_false_res,show get s61 6 = addr (funds a i) from x6,
        show funds a (i+1) = funds a i+8 by unfold funds;omega]
      unfold addr;rw [BitVec.ofNat_add];rfl)
    (Event.mk.injEq .. |>.mpr ⟨H61.pc,H61.sp,rfl,rfl⟩) rfl rfl
  let s63 := (put s62 7 (addr n)).advancePC
  obtain ⟨step62,H63⟩ := logicalStep ha (s := s62) H62 7 (addr n)
    (by decide) (by unfold lengthOf;rw [ite_eq_left hg];decide) (immOp .SUB 7 7 1) (by unfold instruction;rw [ite_eq_left hg];rfl) (by
      change (put s62 7 (AddWithCarry64 (get s62 7) (~~~1) true).1).advancePC = _
      rw [subResult,show get s62 7 = addr (n+1) from x7];unfold addr;rw [BitVec.ofNat_add];simp [BitVec.add_sub_cancel])
    (Event.mk.injEq .. |>.mpr ⟨H62.pc,H62.sp,rfl,rfl⟩) rfl rfl
  have step63 : Fragment e s63 (s63.setPC (s63.pc+(-100))) (quiet e 63) :=
    single ha.1 H63.mem.loaded H63.running H63.pc (by unfold lengthOf;rw [ite_eq_left hg];decide)
      (.b (-100)) (by unfold instruction;rw [ite_eq_left hg];rfl) rfl rfl (by
        rfl) (Event.mk.injEq .. |>.mpr ⟨H63.pc,H63.sp,rfl,rfl⟩)
  have rest : Runs e m a (s63.setPC (s63.pc+(-100))) (payLog e a (i+1) n) :=
    cont _ (H63.jump (-100) (by decide)) ⟨paid,x3,rfl,rfl,rfl,x8,x9,x10,x11,x12⟩
  obtain ⟨f,walk,post⟩ := rest
  exact ⟨f,step60 _ _ (step61 _ _ (step62 _ _ (step63 _ _ (walk)))),post⟩

private theorem publishValue {e : Env} {a : Args} {m : Lantern.Reference.Memory}
    (hg : (shape a).late = true) (he : Entry m a) (ha : admitted e m a)
    {i n : Nat} (count : i+(n+1) = a.count)
    (s59 : State) (H59 : Ready e a 59 s59) (u : Paying m a i (n+1) s59)
    (val : get s59 4 = addr (target a i)) (cont : ∀ s, Ready e a 38 s → Paying m a (i+1) n s → Runs e m a s (payLog e a (i+1) n)) :
    Runs e m a s59 (writeLog e 59 (cell a i) :: (quiet e 60 :: quiet e 61 :: quiet e 62 :: quiet e 63 :: payLog e a (i+1) n)) := by
  have hi : i < a.count := by omega
  have hb := he.bounds
  have hr := he.row hi
  have bound : target a i < 2^64 := by
    unfold target adjust cap;split
    · split <;> omega
    · omega
  obtain ⟨s60,step59,H60,wr,keep⟩ := storeNext ha (s := s59) H59 (r 4) 5 80 (cell a i) (target a i)
    (by unfold lengthOf;rw [ite_eq_left hg];decide) (by unfold instruction;rw [ite_eq_left hg];rfl) (by rw [u.x5,← BitVec.ofNat_add];rfl) val bound
    (by unfold Fits cell;omega) (fun _ h => .inr ⟨i,hi,h⟩)
  have rest := advance hg ha s60 H60 (u.paid.step he hi wr)
    ((keep 3).trans u.x3) ((keep 5).trans u.x5) ((keep 6).trans u.x6) ((keep 7).trans u.x7) ((keep 8).trans u.x8) ((keep 9).trans u.x9) ((keep 10).trans u.x10) ((keep 11).trans u.x11) ((keep 12).trans u.x12) cont
  obtain ⟨f,walk,post⟩ := rest
  exact ⟨f,step59 _ _ (walk),post⟩

private theorem clamp {e : Env} {a : Args} {m : Lantern.Reference.Memory}
    (hg : (shape a).late = true) (he : Entry m a) (ha : admitted e m a)
    {i n : Nat} (count : i+(n+1) = a.count)
    (s56 : State) (H56 : Ready e a 56 s56) (u : Paying m a i (n+1) s56)
    (outside : leaves (a.bal i) (a.eff i)) (value : get s56 4 = addr (a.bal i - a.bal i % 1000000000))
    (lim : get s56 2 = addr (cap a i)) (cont : ∀ s, Ready e a 38 s → Paying m a (i+1) n s → Runs e m a s (payLog e a (i+1) n)) :
    Runs e m a s56 (writeBack e a i (quiet e 60 :: quiet e 61 :: quiet e 62 :: quiet e 63 :: payLog e a (i+1) n)) := by
  have hi : i < a.count := by omega
  have hb := he.bounds
  have hr := he.row hi
  have maxlt : cap a i < 2^64 := by unfold cap;split <;> decide
  let flags56 := (AddWithCarry64 (addr (cap a i)) (~~~(addr (a.bal i - a.bal i % 1000000000))) true).2
  let s57 := (s56.setPState flags56).advancePC
  have step56 : Fragment e s56 (s57) (quiet e 56) :=
    single ha.1 H56.mem.loaded H56.running H56.pc (by unfold lengthOf;rw [ite_eq_left hg];decide)
      (regOp .SUBS .xzr (r 2) (r 4)) (by unfold instruction;rw [ite_eq_left hg];rfl) rfl rfl (by
        rw [cmpStep,show get s56 2 = addr (cap a i) from lim,show get s56 4 = addr (a.bal i - a.bal i % 1000000000) from value] <;> rfl) (Event.mk.injEq .. |>.mpr ⟨H56.pc,H56.sp,rfl,rfl⟩)
  have H57 := H56.flags flags56
  have step57 : Fragment e s57 (if cap a i < a.bal i - a.bal i % 1000000000 then s57.advancePC else s57.setPC (s57.pc+8)) (quiet e 57) :=
    single ha.1 H57.mem.loaded H57.running H57.pc (by unfold lengthOf;rw [ite_eq_left hg];decide)
      (.bCond .CS 8) (by unfold instruction;rw [ite_eq_left hg];rfl) rfl rfl (by
        change (if ConditionHolds .CS flags56 then s57.setPC (s57.pc+8) else s57.advancePC) = _
        unfold flags56
        have eq : (addr (cap a i)).toNat < (addr (a.bal i - a.bal i % 1000000000)).toNat ↔ cap a i < a.bal i - a.bal i % 1000000000 := by rw [BitVec.toNat_ofNat,BitVec.toNat_ofNat,Nat.mod_eq_of_lt (by omega : (cap a i) < 2^64),Nat.mod_eq_of_lt (by omega : (a.bal i - a.bal i % 1000000000) < 2^64)]
        simp only [ConditionHolds,subC,decide_eq_true_eq,← Nat.not_lt,eq,ite_not]) (Event.mk.injEq .. |>.mpr ⟨H57.pc,H57.sp,rfl,rfl⟩)
  let s58 := s57.advancePC
  have H58 : Ready e a 58 s58 := H57.follow
  let s59 := (put s58 4 (addr (cap a i))).advancePC
  obtain ⟨step58,H59⟩ := logicalStep ha (s := s58) H58 4 (addr (cap a i))
    (by decide) (by unfold lengthOf;rw [ite_eq_left hg];decide) (.logicalShift .W64 .ORR (r 4) .xzr (r 2) .LSL 0) (by unfold instruction;rw [ite_eq_left hg];rfl) (by change (put s58 4 (0#64 ||| (get s58 2 <<< 0))).advancePC = _;simp only [BitVec.shiftLeft_zero,BitVec.zero_or];rw [show get s58 2 = addr (cap a i) from lim])
    (Event.mk.injEq .. |>.mpr ⟨H58.pc,H58.sp,rfl,rfl⟩) rfl rfl
  have rest : Runs e m a (if cap a i < a.bal i - a.bal i % 1000000000 then s57.advancePC else s57.setPC (s57.pc+8))
      (if cap a i < a.bal i - a.bal i % 1000000000 then quiet e 58 :: writeLog e 59 (cell a i) :: (quiet e 60 :: quiet e 61 :: quiet e 62 :: quiet e 63 :: payLog e a (i+1) n) else writeLog e 59 (cell a i) :: (quiet e 60 :: quiet e 61 :: quiet e 62 :: quiet e 63 :: payLog e a (i+1) n)) := by
    by_cases lt : cap a i < a.bal i - a.bal i % 1000000000
    · simp only [lt,ite_true]
      have rest := publishValue hg he ha count _ H59 ⟨u.paid,u.x3,u.x5,u.x6,u.x7,u.x8,u.x9,u.x10,u.x11,u.x12⟩
        (by rw [rounded outside,Nat.min_eq_right (by omega)];rfl) cont
      obtain ⟨f,walk,post⟩ := rest
      exact ⟨f,step58 _ _ (walk),post⟩
    · simp only [lt,ite_false]
      exact publishValue hg he ha count _ (H57.jump 8 (by decide)) ⟨u.paid,u.x3,u.x5,u.x6,u.x7,u.x8,u.x9,u.x10,u.x11,u.x12⟩
        (by rw [rounded outside,Nat.min_eq_left (by omega)];exact value) cont
  obtain ⟨f,walk,post⟩ := rest
  exact ⟨f,step56 _ _ (step57 _ _ (walk)),post⟩

private theorem adjustValue {e : Env} {a : Args} {m : Lantern.Reference.Memory}
    (hg : (shape a).late = true) (he : Entry m a) (ha : admitted e m a)
    {i n : Nat} (count : i+(n+1) = a.count)
    (s47 : State) (H47 : Ready e a 47 s47) (u : Paying m a i (n+1) s47)
    (value : get s47 1 = addr (a.bal i))
    (outside : leaves (a.bal i) (a.eff i)) (cont : ∀ s, Ready e a 38 s → Paying m a (i+1) n s → Runs e m a s (payLog e a (i+1) n)) :
    Runs e m a s47 (changeLog e a i (quiet e 60 :: quiet e 61 :: quiet e 62 :: quiet e 63 :: payLog e a (i+1) n)) := by
  have hi : i < a.count := by omega
  have hb := he.bounds
  have hr := he.row hi
  let s48 := (put s47 4 (addr (a.bal i / 1000000000))).advancePC
  obtain ⟨step47,H48⟩ := logicalStep ha (s := s47) H47 4 (addr (a.bal i / 1000000000))
    (by decide) (by unfold lengthOf;rw [ite_eq_left hg];decide) (.dataProc2 .W64 .UDIV (r 4) (r 1) (r 10)) (by unfold instruction;rw [ite_eq_left hg];rfl) (by
      change (put s47 4 (if get s47 10 == 0 then 0 else get s47 1 / get s47 10)).advancePC = _
      rw [u.x10,value]
      have eq : addr (a.bal i) / addr 1000000000 = addr (a.bal i / 1000000000) := by
        apply BitVec.eq_of_toNat_eq
        have := Nat.div_le_self (a.bal i) 1000000000
        rw [BitVec.toNat_udiv,BitVec.toNat_ofNat,Nat.mod_eq_of_lt hr.2.2.2.2.1,
          show (addr 1000000000).toNat = 1000000000 from rfl,BitVec.toNat_ofNat,Nat.mod_eq_of_lt (by omega)]
      rw [eq];rfl)
    (Event.mk.injEq .. |>.mpr ⟨H47.pc,H47.sp,rfl,rfl⟩) rfl rfl
  let s49 := (put s48 4 (addr (a.bal i - a.bal i % 1000000000))).advancePC
  obtain ⟨step48,H49⟩ := logicalStep ha (s := s48) H48 4 (addr (a.bal i - a.bal i % 1000000000))
    (by decide) (by unfold lengthOf;rw [ite_eq_left hg];decide) (.dataProc3 .W64 .MADD (r 4) (r 4) (r 10) .xzr) (by unfold instruction;rw [ite_eq_left hg];rfl) (by
      change (put s48 4 (0#64 + get s48 4 * get s48 10)).advancePC = _
      rw [BitVec.zero_add,show get s48 10 = addr 1000000000 from u.x10,
        show get s48 4 = addr (a.bal i / 1000000000) from rfl,← BitVec.ofNat_mul,
        show a.bal i / 1000000000 * 1000000000 = a.bal i - a.bal i % 1000000000 by
          rw [Nat.mul_comm];have := Nat.mod_add_div (a.bal i) 1000000000;omega])
    (Event.mk.injEq .. |>.mpr ⟨H48.pc,H48.sp,rfl,rfl⟩) rfl rfl
  let s50 := (put s49 2 (addr 32000000000)).advancePC
  obtain ⟨step49,H50⟩ := logicalStep ha (s := s49) H49 2 (addr 32000000000)
    (by decide) (by unfold lengthOf;rw [ite_eq_left hg];decide) (.logicalShift .W64 .ORR (r 2) .xzr (r 11) .LSL 0) (by unfold instruction;rw [ite_eq_left hg];rfl) (by change (put s49 2 (0#64 ||| (get s49 11 <<< 0))).advancePC = _;simp only [BitVec.shiftLeft_zero,BitVec.zero_or];rw [show get s49 11 = addr 32000000000 from u.x11])
    (Event.mk.injEq .. |>.mpr ⟨H49.pc,H49.sp,rfl,rfl⟩) rfl rfl
  obtain ⟨step50,H51⟩ := readStep ha (s := s50) H50 1 5 48 (cursor a i+48)
    (by decide) (by unfold lengthOf;rw [ite_eq_left hg];decide) (by unfold instruction;rw [ite_eq_left hg];rfl) (by have val : get s50 5 = addr (cursor a i) := u.x5;rw [val,← BitVec.ofNat_add]) (fun j hj => (by change Readable a _;rw [← BitVec.ofNat_add];unfold Readable Within;rw [BitVec.toNat_ofNat,Nat.mod_eq_of_lt (by omega)];omega))
  have val50 : u64At s50.mem.read8 (cursor a i+48) = u64At m (cursor a i+48) := by
    exact (u.paid.reads he hi).2.2
  rw [val50] at step50 H51
  let s51 := (put s50 1 (addr (u64At m (cursor a i+48)))).advancePC
  let s52 := (put s51 1 (addr (a.cred i))).advancePC
  obtain ⟨step51,H52⟩ := logicalStep ha (s := s51) H51 1 (addr (a.cred i))
    (by decide) (by unfold lengthOf;rw [ite_eq_left hg];decide) (.logicalImm .W64 .AND (r 1) (r 1) 255) (by unfold instruction;rw [ite_eq_left hg];rfl) (by
      change (put s51 1 (get s51 1 &&& 255)).advancePC = _
      have mask (p : Nat) : addr (u64At m p) &&& 255 = addr (u8At m p) := by
        rw [← low]
        have h : ∀ x : BitVec 64, x &&& 255 = (x.setWidth 8).setWidth 64 := by
          intro x
          apply BitVec.eq_of_toNat_eq
          rw [BitVec.toNat_and,BitVec.toNat_setWidth,BitVec.toNat_setWidth]
          change x.toNat &&& (2^8 - 1) = x.toNat % 2^8 % 2^64
          rw [Nat.and_two_pow_sub_one_eq_mod,Nat.mod_eq_of_lt (by omega : x.toNat % 2^8 < 2^64)]
        rw [h,← BitVec.toNat_inj,BitVec.toNat_setWidth,BitVec.toNat_setWidth,BitVec.toNat_ofNat,
          Nat.mod_eq_of_lt (u64At_lt _ _),BitVec.toNat_ofNat]
      rw [show get s51 1 = addr (u64At m (cursor a i+48)) from rfl,mask,he.credential i hi])
    (Event.mk.injEq .. |>.mpr ⟨H51.pc,H51.sp,rfl,rfl⟩) rfl rfl
  let s53 := (put s52 13 (addr 2)).advancePC
  obtain ⟨step52,H53⟩ := logicalStep ha (s := s52) H52 13 (addr 2)
    (by decide) (by unfold lengthOf;rw [ite_eq_left hg];decide) (movZ 13 2) (by unfold instruction;rw [ite_eq_left hg];rfl) (movZStep e.prog s52 13 2)
    (Event.mk.injEq .. |>.mpr ⟨H52.pc,H52.sp,rfl,rfl⟩) rfl rfl
  have cred : a.cred i < 256 := by rw [← he.credential i hi];exact (byteAt m _).toBitVec.isLt
  let flags53 := (AddWithCarry64 (addr (a.cred i)) (~~~(addr (2))) true).2
  let s54 := (s53.setPState flags53).advancePC
  have step53 : Fragment e s53 (s54) (quiet e 53) :=
    single ha.1 H53.mem.loaded H53.running H53.pc (by unfold lengthOf;rw [ite_eq_left hg];decide)
      (regOp .SUBS .xzr (r 1) (r 13)) (by unfold instruction;rw [ite_eq_left hg];rfl) rfl rfl (by
        rw [cmpStep,show get s53 1 = addr (a.cred i) from rfl,show get s53 13 = addr (2) from rfl] <;> rfl) (Event.mk.injEq .. |>.mpr ⟨H53.pc,H53.sp,rfl,rfl⟩)
  have H54 := H53.flags flags53
  have step54 : Fragment e s54 (if a.cred i = 2 then s54.advancePC else s54.setPC (s54.pc+8)) (quiet e 54) :=
    single ha.1 H54.mem.loaded H54.running H54.pc (by unfold lengthOf;rw [ite_eq_left hg];decide)
      (.bCond .NE 8) (by unfold instruction;rw [ite_eq_left hg];rfl) rfl rfl (by
        change (if ConditionHolds .NE flags53 then s54.setPC (s54.pc+8) else s54.advancePC) = _
        unfold flags53
        simp only [condNE,decide_eq_true_eq,ne_eq,natEq _ _ (show (a.cred i) < 2^64 by omega) (show (2) < 2^64 by omega),ite_not]) (Event.mk.injEq .. |>.mpr ⟨H54.pc,H54.sp,rfl,rfl⟩)
  let s55 := s54.advancePC
  have H55 : Ready e a 55 s55 := H54.follow
  let s56 := (put s55 2 (addr 2048000000000)).advancePC
  obtain ⟨step55,H56⟩ := logicalStep ha (s := s55) H55 2 (addr 2048000000000)
    (by decide) (by unfold lengthOf;rw [ite_eq_left hg];decide) (.logicalShift .W64 .ORR (r 2) .xzr (r 12) .LSL 0) (by unfold instruction;rw [ite_eq_left hg];rfl) (by change (put s55 2 (0#64 ||| (get s55 12 <<< 0))).advancePC = _;simp only [BitVec.shiftLeft_zero,BitVec.zero_or];rw [show get s55 12 = addr 2048000000000 from u.x12])
    (Event.mk.injEq .. |>.mpr ⟨H55.pc,H55.sp,rfl,rfl⟩) rfl rfl
  have rest : Runs e m a (if a.cred i = 2 then s54.advancePC else s54.setPC (s54.pc+8))
      (if a.cred i = 2 then quiet e 55 :: writeBack e a i (quiet e 60 :: quiet e 61 :: quiet e 62 :: quiet e 63 :: payLog e a (i+1) n) else writeBack e a i (quiet e 60 :: quiet e 61 :: quiet e 62 :: quiet e 63 :: payLog e a (i+1) n)) := by
    by_cases yes : a.cred i = 2
    · simp only [yes,ite_true]
      have cl : cap a i = 2048000000000 := ite_eq_left ⟨hg,yes⟩
      have rest := clamp hg he ha count _ H56 ⟨u.paid,u.x3,u.x5,u.x6,u.x7,u.x8,u.x9,u.x10,u.x11,u.x12⟩ outside rfl (by rw [cl];rfl) cont
      obtain ⟨f,walk,post⟩ := rest
      exact ⟨f,step55 _ _ (walk),post⟩
    · simp only [yes,ite_false]
      have cl : cap a i = 32000000000 := ite_eq_right (fun h => yes h.2)
      exact clamp hg he ha count _ (H54.jump 8 (by decide)) ⟨u.paid,u.x3,u.x5,u.x6,u.x7,u.x8,u.x9,u.x10,u.x11,u.x12⟩ outside rfl (by rw [cl];rfl) cont
  obtain ⟨f,walk,post⟩ := rest
  exact ⟨f,step47 _ _ (step48 _ _ (step49 _ _ (step50 _ _ (step51 _ _ (step52 _ _ (step53 _ _ (step54 _ _ (walk)))))))),post⟩

private theorem applyRow {e : Env} {a : Args} {m : Lantern.Reference.Memory}
    (hg : (shape a).late = true) (he : Entry m a) (ha : admitted e m a)
    {i n : Nat} (count : i+(n+1) = a.count)
    (s39 : State) (H39 : Ready e a 39 s39) (u : Paying m a i (n+1) s39)
    (ok : allValid a) (cont : ∀ s, Ready e a 38 s → Paying m a (i+1) n s → Runs e m a s (payLog e a (i+1) n)) :
    Runs e m a s39 (readLog e 39 (funds a i) :: readLog e 40 (cell a i) :: quiet e 41 :: quiet e 42 :: quiet e 43 :: if a.bal i + 250000000 < a.eff i then changeLog e a i (quiet e 60 :: quiet e 61 :: quiet e 62 :: quiet e 63 :: payLog e a (i+1) n) else (quiet e 44 :: quiet e 45 :: quiet e 46 :: if a.eff i + 1250000000 < a.bal i then changeLog e a i (quiet e 60 :: quiet e 61 :: quiet e 62 :: quiet e 63 :: payLog e a (i+1) n) else (quiet e 60 :: quiet e 61 :: quiet e 62 :: quiet e 63 :: payLog e a (i+1) n))) := by
  have hi : i < a.count := by omega
  have hb := he.bounds
  have hr := he.row hi
  have sums := ok i hi
  unfold safe at sums
  obtain ⟨step39,H40⟩ := readStep ha (s := s39) H39 1 6 0 (funds a i)
    (by decide) (by unfold lengthOf;rw [ite_eq_left hg];decide) (by unfold instruction;rw [ite_eq_left hg];rfl) (by have src : get s39 6 = addr (funds a i) := u.x6;rw [src,← BitVec.ofNat_add];rfl) (fun j hj => (by change Readable a _;rw [← BitVec.ofNat_add];unfold Readable Within;rw [BitVec.toNat_ofNat,Nat.mod_eq_of_lt (by omega)];omega))
  have val39 : u64At s39.mem.read8 (funds a i) = a.bal i := by
    exact (u.paid.reads he hi).1
  rw [val39] at step39 H40
  let s40 := (put s39 1 (addr (a.bal i))).advancePC
  obtain ⟨step40,H41⟩ := readStep ha (s := s40) H40 2 5 80 (cell a i)
    (by decide) (by unfold lengthOf;rw [ite_eq_left hg];decide) (by unfold instruction;rw [ite_eq_left hg];rfl) (by have src : get s40 5 = addr (cursor a i) := u.x5;rw [src,← BitVec.ofNat_add];rfl) (fun j hj => (by change Readable a _;rw [← BitVec.ofNat_add];unfold Readable Within;unfold cell;rw [BitVec.toNat_ofNat,Nat.mod_eq_of_lt (by omega)];omega))
  have val40 : u64At s40.mem.read8 (cell a i) = a.eff i := by
    exact (u.paid.reads he hi).2.1
  rw [val40] at step40 H41
  let s41 := (put s40 2 (addr (a.eff i))).advancePC
  let s42 := (put s41 4 (addr (a.bal i + 250000000))).advancePC
  obtain ⟨step41,H42⟩ := logicalStep ha (s := s41) H41 4 (addr (a.bal i + 250000000))
    (by decide) (by unfold lengthOf;rw [ite_eq_left hg];decide) (regOp .ADD (r 4) (r 1) (r 8)) (by unfold instruction;rw [ite_eq_left hg];rfl) (by
      rw [addRegStep,show get s41 1 = addr (a.bal i) from rfl,
        show get s41 8 = addr 250000000 from u.x8,← BitVec.ofNat_add])
    (Event.mk.injEq .. |>.mpr ⟨H41.pc,H41.sp,rfl,rfl⟩) rfl rfl
  let flags42 := (AddWithCarry64 (addr (a.bal i + 250000000)) (~~~(addr (a.eff i))) true).2
  let s43 := (s42.setPState flags42).advancePC
  have step42 : Fragment e s42 (s43) (quiet e 42) :=
    single ha.1 H42.mem.loaded H42.running H42.pc (by unfold lengthOf;rw [ite_eq_left hg];decide)
      (regOp .SUBS .xzr (r 4) (r 2)) (by unfold instruction;rw [ite_eq_left hg];rfl) rfl rfl (by
        rw [cmpStep,show get s42 4 = addr (a.bal i + 250000000) from rfl,show get s42 2 = addr (a.eff i) from rfl] <;> rfl) (Event.mk.injEq .. |>.mpr ⟨H42.pc,H42.sp,rfl,rfl⟩)
  have H43 := H42.flags flags42
  have step43 : Fragment e s43 (if a.bal i + 250000000 < a.eff i then s43.setPC (s43.pc+16) else s43.advancePC) (quiet e 43) :=
    single ha.1 H43.mem.loaded H43.running H43.pc (by unfold lengthOf;rw [ite_eq_left hg];decide)
      (.bCond .CC 16) (by unfold instruction;rw [ite_eq_left hg];rfl) rfl rfl (by
        change (if ConditionHolds .CC flags42 then s43.setPC (s43.pc+16) else s43.advancePC) = _
        unfold flags42
        have eq : (addr (a.bal i + 250000000)).toNat < (addr (a.eff i)).toNat ↔ a.bal i + 250000000 < a.eff i := by rw [BitVec.toNat_ofNat,BitVec.toNat_ofNat,Nat.mod_eq_of_lt (by omega : (a.bal i + 250000000) < 2^64),Nat.mod_eq_of_lt (by omega : (a.eff i) < 2^64)]
        simp only [condCC,BitVec.lt_def,decide_eq_true_eq,eq]) (Event.mk.injEq .. |>.mpr ⟨H43.pc,H43.sp,rfl,rfl⟩)
  have rest : Runs e m a (if a.bal i + 250000000 < a.eff i then s43.setPC (s43.pc+16) else s43.advancePC) (if a.bal i + 250000000 < a.eff i then changeLog e a i (quiet e 60 :: quiet e 61 :: quiet e 62 :: quiet e 63 :: payLog e a (i+1) n) else (quiet e 44 :: quiet e 45 :: quiet e 46 :: if a.eff i + 1250000000 < a.bal i then changeLog e a i (quiet e 60 :: quiet e 61 :: quiet e 62 :: quiet e 63 :: payLog e a (i+1) n) else (quiet e 60 :: quiet e 61 :: quiet e 62 :: quiet e 63 :: payLog e a (i+1) n))) := by
    by_cases down : a.bal i + 250000000 < a.eff i
    · simp only [down,ite_true]
      exact adjustValue hg he ha count _ (H43.jump 16 (by decide)) ⟨u.paid,u.x3,u.x5,u.x6,u.x7,u.x8,u.x9,u.x10,u.x11,u.x12⟩ rfl (Or.inl down) cont
    · simp only [down,ite_false]
      let s44 := s43.advancePC
      have H44 : Ready e a 44 s44 := H43.follow
      let s45 := (put s44 4 (addr (a.eff i + 1250000000))).advancePC
      obtain ⟨step44,H45⟩ := logicalStep ha (s := s44) H44 4 (addr (a.eff i + 1250000000))
        (by decide) (by unfold lengthOf;rw [ite_eq_left hg];decide) (regOp .ADD (r 4) (r 2) (r 9)) (by unfold instruction;rw [ite_eq_left hg];rfl) (by
          rw [addRegStep,show get s44 2 = addr (a.eff i) from rfl,
            show get s44 9 = addr 1250000000 from u.x9,← BitVec.ofNat_add])
        (Event.mk.injEq .. |>.mpr ⟨H44.pc,H44.sp,rfl,rfl⟩) rfl rfl
      let flags45 := (AddWithCarry64 (addr (a.eff i + 1250000000)) (~~~(addr (a.bal i))) true).2
      let s46 := (s45.setPState flags45).advancePC
      have step45 : Fragment e s45 (s46) (quiet e 45) :=
        single ha.1 H45.mem.loaded H45.running H45.pc (by unfold lengthOf;rw [ite_eq_left hg];decide)
          (regOp .SUBS .xzr (r 4) (r 1)) (by unfold instruction;rw [ite_eq_left hg];rfl) rfl rfl (by
            rw [cmpStep,show get s45 4 = addr (a.eff i + 1250000000) from rfl,show get s45 1 = addr (a.bal i) from rfl] <;> rfl) (Event.mk.injEq .. |>.mpr ⟨H45.pc,H45.sp,rfl,rfl⟩)
      have H46 := H45.flags flags45
      have step46 : Fragment e s46 (if a.eff i + 1250000000 < a.bal i then s46.advancePC else s46.setPC (s46.pc+56)) (quiet e 46) :=
        single ha.1 H46.mem.loaded H46.running H46.pc (by unfold lengthOf;rw [ite_eq_left hg];decide)
          (.bCond .CS 56) (by unfold instruction;rw [ite_eq_left hg];rfl) rfl rfl (by
            change (if ConditionHolds .CS flags45 then s46.setPC (s46.pc+56) else s46.advancePC) = _
            unfold flags45
            have eq : (addr (a.eff i + 1250000000)).toNat < (addr (a.bal i)).toNat ↔ a.eff i + 1250000000 < a.bal i := by rw [BitVec.toNat_ofNat,BitVec.toNat_ofNat,Nat.mod_eq_of_lt (by omega : (a.eff i + 1250000000) < 2^64),Nat.mod_eq_of_lt (by omega : (a.bal i) < 2^64)]
            simp only [ConditionHolds,subC,decide_eq_true_eq,← Nat.not_lt,eq,ite_not]) (Event.mk.injEq .. |>.mpr ⟨H46.pc,H46.sp,rfl,rfl⟩)
      have rest : Runs e m a (if a.eff i + 1250000000 < a.bal i then s46.advancePC else s46.setPC (s46.pc+56)) (if a.eff i + 1250000000 < a.bal i then changeLog e a i (quiet e 60 :: quiet e 61 :: quiet e 62 :: quiet e 63 :: payLog e a (i+1) n) else (quiet e 60 :: quiet e 61 :: quiet e 62 :: quiet e 63 :: payLog e a (i+1) n)) := by
        by_cases up : a.eff i + 1250000000 < a.bal i
        · simp only [up,ite_true]
          exact adjustValue hg he ha count _ H46.follow ⟨u.paid,u.x3,u.x5,u.x6,u.x7,u.x8,u.x9,u.x10,u.x11,u.x12⟩ rfl (Or.inr up) cont
        · simp only [up,ite_false]
          exact advance hg ha _ (H46.jump 56 (by decide))
            (u.paid.stay he hi (fun h => h.elim down up)) u.x3 u.x5 u.x6 u.x7 u.x8 u.x9 u.x10 u.x11 u.x12 cont
      obtain ⟨f,walk,post⟩ := rest
      exact ⟨f,step44 _ _ (step45 _ _ (step46 _ _ (walk))),post⟩
  obtain ⟨f,walk,post⟩ := rest
  exact ⟨f,step39 _ _ (step40 _ _ (step41 _ _ (step42 _ _ (step43 _ _ (walk))))),post⟩

private theorem checkRow {e : Env} {a : Args} {m : Lantern.Reference.Memory}
    (hg : (shape a).late = true) (he : Entry m a) (ha : admitted e m a)
    {i n : Nat} (count : i+(n+1) = a.count)
    (s24 : State) (H24 : Ready e a 24 s24) (u : Checking m a i (n+1) s24)
    (past : validThrough a i) (cont : validThrough a (i+1) → ∀ s, Ready e a 23 s → Checking m a (i+1) n s → Runs e m a s (checkLog e a (i+1) n)) :
    Runs e m a s24 (readLog e 24 (funds a i) :: readLog e 25 (cell a i) :: quiet e 26 :: quiet e 27 :: quiet e 28 :: if a.bal i + 250000000 < 2^64 then (if a.bal i + 250000000 < a.eff i then quiet e 29 :: quiet e 30 :: (quiet e 34 :: quiet e 35 :: quiet e 36 :: quiet e 37 :: checkLog e a (i+1) n) else (quiet e 29 :: quiet e 30 :: quiet e 31 :: quiet e 32 :: quiet e 33 :: if a.eff i + 1250000000 < 2^64 then (quiet e 34 :: quiet e 35 :: quiet e 36 :: quiet e 37 :: checkLog e a (i+1) n) else stop e a)) else stop e a) := by
  have hi : i < a.count := by omega
  have hb := he.bounds
  have hr := he.row hi
  obtain ⟨step24,H25⟩ := readStep ha (s := s24) H24 1 14 0 (funds a i)
    (by decide) (by unfold lengthOf;rw [ite_eq_left hg];decide) (by unfold instruction;rw [ite_eq_left hg];rfl) (by have src : get s24 14 = addr (funds a i) := u.x14;rw [src,← BitVec.ofNat_add];rfl) (fun j hj => (by change Readable a _;rw [← BitVec.ofNat_add];unfold Readable Within;rw [BitVec.toNat_ofNat,Nat.mod_eq_of_lt (by omega)];omega))
  have val24 : u64At s24.mem.read8 (funds a i) = a.bal i := by
    change u64At s24.mem.read8 _ = _;rw [u.mem,he.balance i hi]
  rw [val24] at step24 H25
  let s25 := (put s24 1 (addr (a.bal i))).advancePC
  obtain ⟨step25,H26⟩ := readStep ha (s := s25) H25 2 13 80 (cell a i)
    (by decide) (by unfold lengthOf;rw [ite_eq_left hg];decide) (by unfold instruction;rw [ite_eq_left hg];rfl) (by have src : get s25 13 = addr (cursor a i) := u.x13;rw [src,← BitVec.ofNat_add];rfl) (fun j hj => (by change Readable a _;rw [← BitVec.ofNat_add];unfold Readable Within;unfold cell;rw [BitVec.toNat_ofNat,Nat.mod_eq_of_lt (by omega)];omega))
  have val25 : u64At s25.mem.read8 (cell a i) = a.eff i := by
    change u64At s24.mem.read8 _ = _;rw [u.mem,he.effective i hi]
  rw [val25] at step25 H26
  let s26 := (put s25 2 (addr (a.eff i))).advancePC
  let s27 := (put s26 4 (addr (a.bal i + 250000000))).advancePC
  obtain ⟨step26,H27⟩ := logicalStep ha (s := s26) H26 4 (addr (a.bal i + 250000000))
    (by decide) (by unfold lengthOf;rw [ite_eq_left hg];decide) (regOp .ADD (r 4) (r 1) (r 8)) (by unfold instruction;rw [ite_eq_left hg];rfl) (by
      rw [addRegStep,show get s26 1 = addr (a.bal i) from rfl,
        show get s26 8 = addr 250000000 from u.x8,← BitVec.ofNat_add])
    (Event.mk.injEq .. |>.mpr ⟨H26.pc,H26.sp,rfl,rfl⟩) rfl rfl
  let flags27 := (AddWithCarry64 (addr (a.bal i + 250000000)) (~~~(addr (a.bal i))) true).2
  let s28 := (s27.setPState flags27).advancePC
  have step27 : Fragment e s27 (s28) (quiet e 27) :=
    single ha.1 H27.mem.loaded H27.running H27.pc (by unfold lengthOf;rw [ite_eq_left hg];decide)
      (regOp .SUBS .xzr (r 4) (r 1)) (by unfold instruction;rw [ite_eq_left hg];rfl) rfl rfl (by
        rw [cmpStep,show get s27 4 = addr (a.bal i + 250000000) from rfl,show get s27 1 = addr (a.bal i) from rfl] <;> rfl) (Event.mk.injEq .. |>.mpr ⟨H27.pc,H27.sp,rfl,rfl⟩)
  have H28 := H27.flags flags27
  have step28 : Fragment e s28 (if ¬ a.bal i + 250000000 < 2^64 then s28.setPC (s28.pc+160) else s28.advancePC) (quiet e 28) :=
    single ha.1 H28.mem.loaded H28.running H28.pc (by unfold lengthOf;rw [ite_eq_left hg];decide)
      (.bCond .CC 160) (by unfold instruction;rw [ite_eq_left hg];rfl) rfl rfl (by
        change (if ConditionHolds .CC flags27 then s28.setPC (s28.pc+160) else s28.advancePC) = _
        unfold flags27
        have eq : (addr (a.bal i + 250000000)).toNat < (addr (a.bal i)).toNat ↔ ¬ a.bal i + 250000000 < 2^64 := by exact overflow _ _ (by omega) (by decide) (by decide)
        simp only [condCC,BitVec.lt_def,decide_eq_true_eq,eq]) (Event.mk.injEq .. |>.mpr ⟨H28.pc,H28.sp,rfl,rfl⟩)
  have rest : Runs e m a (if ¬ a.bal i + 250000000 < 2^64 then s28.setPC (s28.pc+160) else s28.advancePC) (if a.bal i + 250000000 < 2^64 then (if a.bal i + 250000000 < a.eff i then quiet e 29 :: quiet e 30 :: (quiet e 34 :: quiet e 35 :: quiet e 36 :: quiet e 37 :: checkLog e a (i+1) n) else (quiet e 29 :: quiet e 30 :: quiet e 31 :: quiet e 32 :: quiet e 33 :: if a.eff i + 1250000000 < 2^64 then (quiet e 34 :: quiet e 35 :: quiet e 36 :: quiet e 37 :: checkLog e a (i+1) n) else stop e a)) else stop e a) := by
    by_cases ok : a.bal i + 250000000 < 2^64
    · simp only [ok,not_true_eq_false,ite_true,ite_false]
      let s29 := s28.advancePC
      have H29 : Ready e a 29 s29 := H28.follow
      let flags29 := (AddWithCarry64 (addr (a.bal i + 250000000)) (~~~(addr (a.eff i))) true).2
      let s30 := (s29.setPState flags29).advancePC
      have step29 : Fragment e s29 (s30) (quiet e 29) :=
        single ha.1 H29.mem.loaded H29.running H29.pc (by unfold lengthOf;rw [ite_eq_left hg];decide)
          (regOp .SUBS .xzr (r 4) (r 2)) (by unfold instruction;rw [ite_eq_left hg];rfl) rfl rfl (by
            rw [cmpStep,show get s29 4 = addr (a.bal i + 250000000) from rfl,show get s29 2 = addr (a.eff i) from rfl] <;> rfl) (Event.mk.injEq .. |>.mpr ⟨H29.pc,H29.sp,rfl,rfl⟩)
      have H30 := H29.flags flags29
      have step30 : Fragment e s30 (if a.bal i + 250000000 < a.eff i then s30.setPC (s30.pc+16) else s30.advancePC) (quiet e 30) :=
        single ha.1 H30.mem.loaded H30.running H30.pc (by unfold lengthOf;rw [ite_eq_left hg];decide)
          (.bCond .CC 16) (by unfold instruction;rw [ite_eq_left hg];rfl) rfl rfl (by
            change (if ConditionHolds .CC flags29 then s30.setPC (s30.pc+16) else s30.advancePC) = _
            unfold flags29
            have eq : (addr (a.bal i + 250000000)).toNat < (addr (a.eff i)).toNat ↔ a.bal i + 250000000 < a.eff i := by rw [BitVec.toNat_ofNat,BitVec.toNat_ofNat,Nat.mod_eq_of_lt (by omega : (a.bal i + 250000000) < 2^64),Nat.mod_eq_of_lt (by omega : (a.eff i) < 2^64)]
            simp only [condCC,BitVec.lt_def,decide_eq_true_eq,eq]) (Event.mk.injEq .. |>.mpr ⟨H30.pc,H30.sp,rfl,rfl⟩)
      have rest : Runs e m a (if a.bal i + 250000000 < a.eff i then s30.setPC (s30.pc+16) else s30.advancePC) (if a.bal i + 250000000 < a.eff i then (quiet e 34 :: quiet e 35 :: quiet e 36 :: quiet e 37 :: checkLog e a (i+1) n)
          else quiet e 31 :: quiet e 32 :: quiet e 33 :: if a.eff i + 1250000000 < 2^64 then (quiet e 34 :: quiet e 35 :: quiet e 36 :: quiet e 37 :: checkLog e a (i+1) n) else stop e a) := by
        by_cases down : a.bal i + 250000000 < a.eff i
        · simp only [down,ite_true]
          exact advanceCheck hg he ha count _ (H30.jump 16 (by decide)) ⟨u.mem,u.x3,u.x5,u.x6,u.x7,u.x8,u.x9,u.x10,u.x11,u.x12,u.x13,u.x14,u.x15⟩ ⟨ok,Or.inl down⟩ past cont
        · simp only [down,ite_false]
          let s31 := s30.advancePC
          have H31 : Ready e a 31 s31 := H30.follow
          let s32 := (put s31 4 (addr (a.eff i + 1250000000))).advancePC
          obtain ⟨step31,H32⟩ := logicalStep ha (s := s31) H31 4 (addr (a.eff i + 1250000000))
            (by decide) (by unfold lengthOf;rw [ite_eq_left hg];decide) (regOp .ADD (r 4) (r 2) (r 9)) (by unfold instruction;rw [ite_eq_left hg];rfl) (by
              rw [addRegStep,show get s31 2 = addr (a.eff i) from rfl,
                show get s31 9 = addr 1250000000 from u.x9,← BitVec.ofNat_add])
            (Event.mk.injEq .. |>.mpr ⟨H31.pc,H31.sp,rfl,rfl⟩) rfl rfl
          let flags32 := (AddWithCarry64 (addr (a.eff i + 1250000000)) (~~~(addr (a.eff i))) true).2
          let s33 := (s32.setPState flags32).advancePC
          have step32 : Fragment e s32 (s33) (quiet e 32) :=
            single ha.1 H32.mem.loaded H32.running H32.pc (by unfold lengthOf;rw [ite_eq_left hg];decide)
              (regOp .SUBS .xzr (r 4) (r 2)) (by unfold instruction;rw [ite_eq_left hg];rfl) rfl rfl (by
                rw [cmpStep,show get s32 4 = addr (a.eff i + 1250000000) from rfl,show get s32 2 = addr (a.eff i) from rfl] <;> rfl) (Event.mk.injEq .. |>.mpr ⟨H32.pc,H32.sp,rfl,rfl⟩)
          have H33 := H32.flags flags32
          have step33 : Fragment e s33 (if ¬ a.eff i + 1250000000 < 2^64 then s33.setPC (s33.pc+140) else s33.advancePC) (quiet e 33) :=
            single ha.1 H33.mem.loaded H33.running H33.pc (by unfold lengthOf;rw [ite_eq_left hg];decide)
              (.bCond .CC 140) (by unfold instruction;rw [ite_eq_left hg];rfl) rfl rfl (by
                change (if ConditionHolds .CC flags32 then s33.setPC (s33.pc+140) else s33.advancePC) = _
                unfold flags32
                have eq : (addr (a.eff i + 1250000000)).toNat < (addr (a.eff i)).toNat ↔ ¬ a.eff i + 1250000000 < 2^64 := by exact overflow _ _ (by omega) (by decide) (by decide)
                simp only [condCC,BitVec.lt_def,decide_eq_true_eq,eq]) (Event.mk.injEq .. |>.mpr ⟨H33.pc,H33.sp,rfl,rfl⟩)
          have rest : Runs e m a (if ¬ a.eff i + 1250000000 < 2^64 then s33.setPC (s33.pc+140) else s33.advancePC)
              (if a.eff i + 1250000000 < 2^64 then (quiet e 34 :: quiet e 35 :: quiet e 36 :: quiet e 37 :: checkLog e a (i+1) n) else stop e a) := by
            by_cases up : a.eff i + 1250000000 < 2^64
            · simp only [up,not_true_eq_false,ite_true,ite_false]
              exact advanceCheck hg he ha count _ H33.follow ⟨u.mem,u.x3,u.x5,u.x6,u.x7,u.x8,u.x9,u.x10,u.x11,u.x12,u.x13,u.x14,u.x15⟩ ⟨ok,Or.inr up⟩ past cont
            · simp only [up,not_false_eq_true,ite_true,ite_false]
              exact endstop hg he ha _ (H33.jump 140 (by decide)) u.x3
                (fun h => up ((h i hi).2.resolve_left down)) u.mem
          obtain ⟨f,walk,post⟩ := rest
          exact ⟨f,step31 _ _ (step32 _ _ (step33 _ _ (walk))),post⟩
      by_cases down : a.bal i + 250000000 < a.eff i
      · simp only [down,ite_true] at step30 rest ⊢
        obtain ⟨f,walk,post⟩ := rest
        exact ⟨f,step29 _ _ (step30 _ _ (walk)),post⟩
      · simp only [down,ite_false] at step30 rest ⊢
        obtain ⟨f,walk,post⟩ := rest
        exact ⟨f,step29 _ _ (step30 _ _ (walk)),post⟩
    · simp only [ok,not_false_eq_true,ite_true,ite_false]
      exact endstop hg he ha _ (H28.jump 160 (by decide)) u.x3
        (fun h => ok (h i hi).1) u.mem
  obtain ⟨f,walk,post⟩ := rest
  exact ⟨f,step24 _ _ (step25 _ _ (step26 _ _ (step27 _ _ (step28 _ _ (walk))))),post⟩

private theorem payLoop {e : Env} {a : Args} {m : Lantern.Reference.Memory}
    (hg : (shape a).late = true) (he : Entry m a) (ha : admitted e m a) (n i : Nat) (count : i+n = a.count)
    (s38 : State) (H38 : Ready e a 38 s38) (u : Paying m a i n s38) (ok : allValid a) :
    Runs e m a s38 (payLog e a i n) := by
  have hb := he.bounds
  induction n generalizing i s38 with
  | zero =>
    have step38 : Fragment e s38 (s38.setPC (s38.pc+104)) (quiet e 38) :=
      single ha.1 H38.mem.loaded H38.running H38.pc (by unfold lengthOf;rw [ite_eq_left hg];decide)
        (.cbz .W64 false (r 7) 104) (by unfold instruction;rw [ite_eq_left hg];rfl) rfl rfl (by
          change (if get s38 7 == 0 then s38.setPC (s38.pc+104) else s38.advancePC) = _
          rw [u.x7];rfl) (Event.mk.injEq .. |>.mpr ⟨H38.pc,H38.sp,rfl,rfl⟩)
    have eq : i = a.count := by omega
    subst i
    have rest := endsuccess hg he ha _ (H38.jump 104 (by decide)) u.x3 ok u.paid
    obtain ⟨f,walk,post⟩ := rest
    exact ⟨f,step38 _ _ (walk),post⟩
  | succ n ih =>
    have step38 : Fragment e s38 (s38.advancePC) (quiet e 38) :=
      single ha.1 H38.mem.loaded H38.running H38.pc (by unfold lengthOf;rw [ite_eq_left hg];decide)
        (.cbz .W64 false (r 7) 104) (by unfold instruction;rw [ite_eq_left hg];rfl) rfl rfl (by
          change (if get s38 7 == 0 then s38.setPC (s38.pc+104) else s38.advancePC) = _
          have nz : addr (n+1) ≠ 0 := fun h => Nat.succ_ne_zero n ((natEq (n+1) 0 (by omega) (by decide)).mp h)
          simp only [u.x7,beq_iff_eq,nz,ite_false]) (Event.mk.injEq .. |>.mpr ⟨H38.pc,H38.sp,rfl,rfl⟩)
    have rest := applyRow hg he ha count _ H38.follow ⟨u.paid,u.x3,u.x5,u.x6,u.x7,u.x8,u.x9,u.x10,u.x11,u.x12⟩ ok
      (fun t ht paid => ih (i+1) (by omega) t ht paid)
    obtain ⟨f,walk,post⟩ := rest
    exact ⟨f,step38 _ _ (walk),post⟩

private theorem checkLoop {e : Env} {a : Args} {m : Lantern.Reference.Memory}
    (hg : (shape a).late = true) (he : Entry m a) (ha : admitted e m a) (n i : Nat) (count : i+n = a.count)
    (s23 : State) (H23 : Ready e a 23 s23) (u : Checking m a i n s23) (past : validThrough a i) :
    Runs e m a s23 (checkLog e a i n) := by
  have hb := he.bounds
  induction n generalizing i s23 with
  | zero =>
    have step23 : Fragment e s23 (s23.setPC (s23.pc+60)) (quiet e 23) :=
      single ha.1 H23.mem.loaded H23.running H23.pc (by unfold lengthOf;rw [ite_eq_left hg];decide)
        (.cbz .W64 false (r 15) 60) (by unfold instruction;rw [ite_eq_left hg];rfl) rfl rfl (by
          change (if get s23 15 == 0 then s23.setPC (s23.pc+60) else s23.advancePC) = _
          rw [u.x15];rfl) (Event.mk.injEq .. |>.mpr ⟨H23.pc,H23.sp,rfl,rfl⟩)
    have eq : i = a.count := by omega
    subst i
    have r : Applied m a 0 s23.mem.read8 := by rw [u.mem];exact start m a
    have rest := payLoop hg he ha a.count 0 (by omega) _ (H23.jump 60 (by decide))
      ⟨r,u.x3,u.x5,u.x6,u.x7,u.x8,u.x9,u.x10,u.x11,u.x12⟩ past
    obtain ⟨f,walk,post⟩ := rest
    exact ⟨f,step23 _ _ (walk),post⟩
  | succ n ih =>
    have step23 : Fragment e s23 (s23.advancePC) (quiet e 23) :=
      single ha.1 H23.mem.loaded H23.running H23.pc (by unfold lengthOf;rw [ite_eq_left hg];decide)
        (.cbz .W64 false (r 15) 60) (by unfold instruction;rw [ite_eq_left hg];rfl) rfl rfl (by
          change (if get s23 15 == 0 then s23.setPC (s23.pc+60) else s23.advancePC) = _
          have nz : addr (n+1) ≠ 0 := fun h => Nat.succ_ne_zero n ((natEq (n+1) 0 (by omega) (by decide)).mp h)
          simp only [u.x15,beq_iff_eq,nz,ite_false]) (Event.mk.injEq .. |>.mpr ⟨H23.pc,H23.sp,rfl,rfl⟩)
    have rest := checkRow hg he ha count _ H23.follow ⟨u.mem,u.x3,u.x5,u.x6,u.x7,u.x8,u.x9,u.x10,u.x11,u.x12,u.x13,u.x14,u.x15⟩ past
      (fun next t ht checked => ih (i+1) (by omega) t ht checked next)
    obtain ⟨f,walk,post⟩ := rest
    exact ⟨f,step23 _ _ (walk),post⟩
theorem run (e : Env) (m : Lantern.Reference.Memory) (a : Args)
    (hg : (shape a).late = true) (he : Entry m a) (ha : admitted e m a) :
    Runs e m a e.state (trace e a) := by
  let s0 := e.state
  have H0 : Ready e a 0 s0 :=
    ⟨by simpa [s0,pcAt,ha.1.offset] using ha.2.pc,ha.2.running,
      ⟨ha.2.loaded,fun _ => rfl,fun _ h => h⟩,rfl,rfl,fun _ _ _ => rfl⟩
  have mem : s0.mem.read8 = m := funext ha.2.memory
  have x0 : get s0 0 = addr a.state := ha.2.argRegs 0 (by simp [argsList])

  have x3 : get s0 3 = addr a.out := ha.2.argRegs 3 (by simp [argsList])
  have hb := he.bounds
  have c0 : cursor a 0 ≤ cursor a a.count := by unfold cursor;omega
  have f0 : funds a 0 ≤ funds a a.count := by unfold funds;omega
  let s1 := (put s0 4 (addr (valRef (shape a)%65536))).advancePC
  obtain ⟨step0,H1⟩ := logicalStep ha (s := s0) H0 4 (addr (valRef (shape a)%65536))
    (by decide) (by unfold lengthOf;rw [ite_eq_left hg];decide) (movZ 4 (valRef (shape a) % 65536)) (by unfold instruction;rw [ite_eq_left hg];rfl) (by
      have h : ∀ p, e.prog.evalInst (movZ 4 (valRef p % 65536)) s0 =
          (put s0 4 (addr (valRef p%65536))).advancePC := by intro p;cases p <;> rfl
      exact h (shape a))
    (Event.mk.injEq .. |>.mpr ⟨H0.pc,H0.sp,rfl,rfl⟩) rfl rfl
  let s2 := (put s1 4 (addr (valRef (shape a)))).advancePC
  obtain ⟨step1,H2⟩ := logicalStep ha (s := s1) H1 4 (addr (valRef (shape a)))
    (by decide) (by unfold lengthOf;rw [ite_eq_left hg];decide) (.moveWide .W64 .MOVK (r 4) (BitVec.ofNat 16 (valRef (shape a) / 65536)) 16) (by unfold instruction;rw [ite_eq_left hg];rfl) (by
      have v : ∀ p, e.prog.evalInst (.moveWide .W64 .MOVK (r 4) (BitVec.ofNat 16 (valRef p / 65536)) 16) s1 =
          (put s1 4 ((get s1 4 &&& ~~~(65535#64 <<< 16)) |||
            ((BitVec.ofNat 16 (valRef p / 65536)).zeroExtend 64 <<< 16))).advancePC := by
        intro p
        simp only [Program.evalInst,execInstWithSvc,execMoveWide,State.readReg,State.writeReg]
      rw [v,show get s1 4 = addr (valRef (shape a)%65536) from rfl]
      cases shape a <;> rfl)
    (Event.mk.injEq .. |>.mpr ⟨H1.pc,H1.sp,rfl,rfl⟩) rfl rfl
  let s3 := (put s2 4 (addr (headAt a))).advancePC
  obtain ⟨step2,H3⟩ := logicalStep ha (s := s2) H2 4 (addr (headAt a))
    (by decide) (by unfold lengthOf;rw [ite_eq_left hg];decide) (regOp .ADD (r 4) (r 0) (r 4)) (by unfold instruction;rw [ite_eq_left hg];rfl) (by
      rw [addRegStep,show get s2 0 = addr a.state from x0,
        show get s2 4 = addr (valRef (shape a)) from rfl,← BitVec.ofNat_add]
      rfl)
    (Event.mk.injEq .. |>.mpr ⟨H2.pc,H2.sp,rfl,rfl⟩) rfl rfl
  obtain ⟨step3,H4⟩ := readStep ha (s := s3) H3 5 4 0 (headAt a)
    (by decide) (by unfold lengthOf;rw [ite_eq_left hg];decide) (by unfold instruction;rw [ite_eq_left hg];rfl) (by have x4 : get s3 4 = addr (headAt a) := rfl;rw [x4,← BitVec.ofNat_add] <;> rfl) (fun j hj => (by change Readable a _;rw [← BitVec.ofNat_add];unfold Readable Within;rw [BitVec.toNat_ofNat,Nat.mod_eq_of_lt (by omega)];omega))
  have val3 : u64At s3.mem.read8 (headAt a) = a.vals := by
    change u64At s0.mem.read8 _ = _;rw [mem,he.valsEq]
  rw [val3] at step3 H4
  let s4 := (put s3 5 (addr (a.vals))).advancePC
  let s5 := (put s4 5 (addr (cursor a 0))).advancePC
  obtain ⟨step4,H5⟩ := logicalStep ha (s := s4) H4 5 (addr (cursor a 0))
    (by decide) (by unfold lengthOf;rw [ite_eq_left hg];decide) (regOp .ADD (r 5) (r 0) (r 5)) (by unfold instruction;rw [ite_eq_left hg];rfl) (by
      rw [addRegStep,show get s4 0 = addr a.state from x0,
        show get s4 5 = addr (a.vals) from rfl,← BitVec.ofNat_add]
      rfl)
    (Event.mk.injEq .. |>.mpr ⟨H4.pc,H4.sp,rfl,rfl⟩) rfl rfl
  obtain ⟨step5,H6⟩ := readStep ha (s := s5) H5 6 4 16 (headAt a+16)
    (by decide) (by unfold lengthOf;rw [ite_eq_left hg];decide) (by unfold instruction;rw [ite_eq_left hg];rfl) (by have x4 : get s5 4 = addr (headAt a) := rfl;rw [x4,← BitVec.ofNat_add] <;> rfl) (fun j hj => (by change Readable a _;rw [← BitVec.ofNat_add];unfold Readable Within;rw [BitVec.toNat_ofNat,Nat.mod_eq_of_lt (by omega)];omega))
  have val5 : u64At s5.mem.read8 (headAt a+16) = a.bals := by
    change u64At s0.mem.read8 _ = _;rw [mem,he.balsEq]
  rw [val5] at step5 H6
  let s6 := (put s5 6 (addr (a.bals))).advancePC
  let s7 := (put s6 6 (addr (funds a 0))).advancePC
  obtain ⟨step6,H7⟩ := logicalStep ha (s := s6) H6 6 (addr (funds a 0))
    (by decide) (by unfold lengthOf;rw [ite_eq_left hg];decide) (regOp .ADD (r 6) (r 0) (r 6)) (by unfold instruction;rw [ite_eq_left hg];rfl) (by
      rw [addRegStep,show get s6 0 = addr a.state from x0,
        show get s6 6 = addr (a.bals) from rfl,← BitVec.ofNat_add]
      rfl)
    (Event.mk.injEq .. |>.mpr ⟨H6.pc,H6.sp,rfl,rfl⟩) rfl rfl
  obtain ⟨step7,H8⟩ := readStep ha (s := s7) H7 7 4 8 (headAt a+8)
    (by decide) (by unfold lengthOf;rw [ite_eq_left hg];decide) (by unfold instruction;rw [ite_eq_left hg];rfl) (by have x4 : get s7 4 = addr (headAt a) := rfl;rw [x4,← BitVec.ofNat_add] <;> rfl) (fun j hj => (by change Readable a _;rw [← BitVec.ofNat_add];unfold Readable Within;rw [BitVec.toNat_ofNat,Nat.mod_eq_of_lt (by omega)];omega))
  have val7 : u64At s7.mem.read8 (headAt a+8) = a.count := by
    change u64At s0.mem.read8 _ = _;rw [mem,he.countEq]
  rw [val7] at step7 H8
  let s8 := (put s7 7 (addr (a.count))).advancePC
  let s9 := (put s8 8 (addr 45696)).advancePC
  obtain ⟨step8,H9⟩ := logicalStep ha (s := s8) H8 8 (addr 45696)
    (by decide) (by unfold lengthOf;rw [ite_eq_left hg];decide) (.moveWide .W64 .MOVZ (r 8) 45696 0) (by unfold instruction;rw [ite_eq_left hg];rfl) (rfl)
    (Event.mk.injEq .. |>.mpr ⟨H8.pc,H8.sp,rfl,rfl⟩) rfl rfl
  let s10 := (put s9 8 (addr 250000000)).advancePC
  obtain ⟨step9,H10⟩ := logicalStep ha (s := s9) H9 8 (addr 250000000)
    (by decide) (by unfold lengthOf;rw [ite_eq_left hg];decide) (.moveWide .W64 .MOVK (r 8) 3814 16) (by unfold instruction;rw [ite_eq_left hg];rfl) (by
      simp only [Program.evalInst,execInstWithSvc,execMoveWide,State.readReg,State.writeReg]
      rw [show s9.readReg64 (r 8) = addr 45696 from rfl]
      rfl)
    (Event.mk.injEq .. |>.mpr ⟨H9.pc,H9.sp,rfl,rfl⟩) rfl rfl
  let s11 := (put s10 9 (addr 31872)).advancePC
  obtain ⟨step10,H11⟩ := logicalStep ha (s := s10) H10 9 (addr 31872)
    (by decide) (by unfold lengthOf;rw [ite_eq_left hg];decide) (.moveWide .W64 .MOVZ (r 9) 31872 0) (by unfold instruction;rw [ite_eq_left hg];rfl) (rfl)
    (Event.mk.injEq .. |>.mpr ⟨H10.pc,H10.sp,rfl,rfl⟩) rfl rfl
  let s12 := (put s11 9 (addr 1250000000)).advancePC
  obtain ⟨step11,H12⟩ := logicalStep ha (s := s11) H11 9 (addr 1250000000)
    (by decide) (by unfold lengthOf;rw [ite_eq_left hg];decide) (.moveWide .W64 .MOVK (r 9) 19073 16) (by unfold instruction;rw [ite_eq_left hg];rfl) (by
      simp only [Program.evalInst,execInstWithSvc,execMoveWide,State.readReg,State.writeReg]
      rw [show s11.readReg64 (r 9) = addr 31872 from rfl]
      rfl)
    (Event.mk.injEq .. |>.mpr ⟨H11.pc,H11.sp,rfl,rfl⟩) rfl rfl
  let s13 := (put s12 10 (addr 51712)).advancePC
  obtain ⟨step12,H13⟩ := logicalStep ha (s := s12) H12 10 (addr 51712)
    (by decide) (by unfold lengthOf;rw [ite_eq_left hg];decide) (.moveWide .W64 .MOVZ (r 10) 51712 0) (by unfold instruction;rw [ite_eq_left hg];rfl) (rfl)
    (Event.mk.injEq .. |>.mpr ⟨H12.pc,H12.sp,rfl,rfl⟩) rfl rfl
  let s14 := (put s13 10 (addr 1000000000)).advancePC
  obtain ⟨step13,H14⟩ := logicalStep ha (s := s13) H13 10 (addr 1000000000)
    (by decide) (by unfold lengthOf;rw [ite_eq_left hg];decide) (.moveWide .W64 .MOVK (r 10) 15258 16) (by unfold instruction;rw [ite_eq_left hg];rfl) (by
      simp only [Program.evalInst,execInstWithSvc,execMoveWide,State.readReg,State.writeReg]
      rw [show s13.readReg64 (r 10) = addr 51712 from rfl]
      rfl)
    (Event.mk.injEq .. |>.mpr ⟨H13.pc,H13.sp,rfl,rfl⟩) rfl rfl
  let s15 := (put s14 11 (addr 16384)).advancePC
  obtain ⟨step14,H15⟩ := logicalStep ha (s := s14) H14 11 (addr 16384)
    (by decide) (by unfold lengthOf;rw [ite_eq_left hg];decide) (.moveWide .W64 .MOVZ (r 11) 16384 0) (by unfold instruction;rw [ite_eq_left hg];rfl) (rfl)
    (Event.mk.injEq .. |>.mpr ⟨H14.pc,H14.sp,rfl,rfl⟩) rfl rfl
  let s16 := (put s15 11 (addr 1935228928)).advancePC
  obtain ⟨step15,H16⟩ := logicalStep ha (s := s15) H15 11 (addr 1935228928)
    (by decide) (by unfold lengthOf;rw [ite_eq_left hg];decide) (.moveWide .W64 .MOVK (r 11) 29529 16) (by unfold instruction;rw [ite_eq_left hg];rfl) (by
      simp only [Program.evalInst,execInstWithSvc,execMoveWide,State.readReg,State.writeReg]
      rw [show s15.readReg64 (r 11) = addr 16384 from rfl]
      rfl)
    (Event.mk.injEq .. |>.mpr ⟨H15.pc,H15.sp,rfl,rfl⟩) rfl rfl
  let s17 := (put s16 11 (addr 32000000000)).advancePC
  obtain ⟨step16,H17⟩ := logicalStep ha (s := s16) H16 11 (addr 32000000000)
    (by decide) (by unfold lengthOf;rw [ite_eq_left hg];decide) (.moveWide .W64 .MOVK (r 11) 7 32) (by unfold instruction;rw [ite_eq_left hg];rfl) (by
      simp only [Program.evalInst,execInstWithSvc,execMoveWide,State.readReg,State.writeReg]
      rw [show s16.readReg64 (r 11) = addr 1935228928 from rfl]
      rfl)
    (Event.mk.injEq .. |>.mpr ⟨H16.pc,H16.sp,rfl,rfl⟩) rfl rfl
  let s18 := (put s17 12 (addr 0)).advancePC
  obtain ⟨step17,H18⟩ := logicalStep ha (s := s17) H17 12 (addr 0)
    (by decide) (by unfold lengthOf;rw [ite_eq_left hg];decide) (.moveWide .W64 .MOVZ (r 12) 0 0) (by unfold instruction;rw [ite_eq_left hg];rfl) (rfl)
    (Event.mk.injEq .. |>.mpr ⟨H17.pc,H17.sp,rfl,rfl⟩) rfl rfl
  let s19 := (put s18 12 (addr 3595567104)).advancePC
  obtain ⟨step18,H19⟩ := logicalStep ha (s := s18) H18 12 (addr 3595567104)
    (by decide) (by unfold lengthOf;rw [ite_eq_left hg];decide) (.moveWide .W64 .MOVK (r 12) 54864 16) (by unfold instruction;rw [ite_eq_left hg];rfl) (by
      simp only [Program.evalInst,execInstWithSvc,execMoveWide,State.readReg,State.writeReg]
      rw [show s18.readReg64 (r 12) = addr 0 from rfl]
      rfl)
    (Event.mk.injEq .. |>.mpr ⟨H18.pc,H18.sp,rfl,rfl⟩) rfl rfl
  let s20 := (put s19 12 (addr 2048000000000)).advancePC
  obtain ⟨step19,H20⟩ := logicalStep ha (s := s19) H19 12 (addr 2048000000000)
    (by decide) (by unfold lengthOf;rw [ite_eq_left hg];decide) (.moveWide .W64 .MOVK (r 12) 476 32) (by unfold instruction;rw [ite_eq_left hg];rfl) (by
      simp only [Program.evalInst,execInstWithSvc,execMoveWide,State.readReg,State.writeReg]
      rw [show s19.readReg64 (r 12) = addr 3595567104 from rfl]
      rfl)
    (Event.mk.injEq .. |>.mpr ⟨H19.pc,H19.sp,rfl,rfl⟩) rfl rfl
  let s21 := (put s20 13 (addr (cursor a 0))).advancePC
  obtain ⟨step20,H21⟩ := logicalStep ha (s := s20) H20 13 (addr (cursor a 0))
    (by decide) (by unfold lengthOf;rw [ite_eq_left hg];decide) (.logicalShift .W64 .ORR (r 13) .xzr (r 5) .LSL 0) (by unfold instruction;rw [ite_eq_left hg];rfl) (by change (put s20 13 (0#64 ||| (get s20 5 <<< 0))).advancePC = _;simp only [BitVec.shiftLeft_zero,BitVec.zero_or];rfl)
    (Event.mk.injEq .. |>.mpr ⟨H20.pc,H20.sp,rfl,rfl⟩) rfl rfl
  let s22 := (put s21 14 (addr (funds a 0))).advancePC
  obtain ⟨step21,H22⟩ := logicalStep ha (s := s21) H21 14 (addr (funds a 0))
    (by decide) (by unfold lengthOf;rw [ite_eq_left hg];decide) (.logicalShift .W64 .ORR (r 14) .xzr (r 6) .LSL 0) (by unfold instruction;rw [ite_eq_left hg];rfl) (by change (put s21 14 (0#64 ||| (get s21 6 <<< 0))).advancePC = _;simp only [BitVec.shiftLeft_zero,BitVec.zero_or];rfl)
    (Event.mk.injEq .. |>.mpr ⟨H21.pc,H21.sp,rfl,rfl⟩) rfl rfl
  let s23 := (put s22 15 (addr (a.count))).advancePC
  obtain ⟨step22,H23⟩ := logicalStep ha (s := s22) H22 15 (addr (a.count))
    (by decide) (by unfold lengthOf;rw [ite_eq_left hg];decide) (.logicalShift .W64 .ORR (r 15) .xzr (r 7) .LSL 0) (by unfold instruction;rw [ite_eq_left hg];rfl) (by change (put s22 15 (0#64 ||| (get s22 7 <<< 0))).advancePC = _;simp only [BitVec.shiftLeft_zero,BitVec.zero_or];rfl)
    (Event.mk.injEq .. |>.mpr ⟨H22.pc,H22.sp,rfl,rfl⟩) rfl rfl
  have rest := checkLoop hg he ha a.count 0 (by omega) s23 H23
    ⟨mem,x3,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl⟩ (by intro i hi;omega)
  obtain ⟨f,walk,post⟩ := rest
  exact ⟨f,step0 _ _ (step1 _ _ (step2 _ _ (step3 _ _ (step4 _ _ (step5 _ _ (step6 _ _ (step7 _ _ (step8 _ _ (step9 _ _ (step10 _ _ (step11 _ _ (step12 _ _ (step13 _ _ (step14 _ _ (step15 _ _ (step16 _ _ (step17 _ _ (step18 _ _ (step19 _ _ (step20 _ _ (step21 _ _ (step22 _ _ (walk))))))))))))))))))))))),post⟩
end PostFork
def footprint (e : Env) (_m : Lantern.Reference.Memory) (a : Args) :=
  if (shape a).late = true then PostFork.trace e a else PreFork.trace e a

theorem execution (e : Env) (m : Lantern.Reference.Memory) (a : Args)
    (he : Entry m a) (ha : admitted e m a) : Runs e m a e.state (footprint e m a) := by
  unfold footprint;split
  · next hg => exact PostFork.run e m a hg he ha
  · next hg => exact PreFork.run e m a hg he ha

theorem safety (e : Env) (m : Lantern.Reference.Memory) (a : Args) (he : Entry m a) :
    Safe e a (footprint e m a) (stepBound m a) := by
  unfold footprint;split
  · next hg => exact PostFork.safeTrace e m a he
  · next hg => exact PreFork.safeTrace e m a he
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
    fun bad => (bad out.1).elim, fun _ => rfl, ?_, ?_, hs.steps, rfl⟩, retOk.1⟩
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
  · exact PostFork.same hp a
  · exact PreFork.same hp a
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

abbrev ControlTrace := Lantern.Reference.ProcessEffectiveBalanceUpdates.ControlTrace machine controlExecution

theorem controlTrace : ControlTrace := by
  intro e₁ e₂ m₁ m₂ a f₁ f₂ pcs₁ pcs₂ he₁ he₂ ha₁ ha₂ hp hm ex₁ ex₂
  obtain ⟨_, hw₁, _⟩ := execution e₁ m₁ a he₁ ha₁
  obtain ⟨_, hw₂, _⟩ := execution e₂ m₂ a he₂ ha₂
  obtain ⟨t₁, hx₁, rfl⟩ := ex₁
  obtain ⟨t₂, hx₂, rfl⟩ := ex₂
  rw [(DWalk.unique hx₁ hw₁).2, (DWalk.unique hx₂ hw₂).2]
  exact congrArg (List.map Event.pc) (sameLog he₁ hp hm)
private def sampleArgs : Args :=
  ⟨.minimal,.capella,0x2000000,0x2010000,0x2011000,0x2012000,0x8000,8,0x4000,0x4000,0,
    fun _ => 0,fun _ => 0,fun _ => 0⟩
private def sampleBase : Lantern.Reference.Address := 0x37b040
private def sampleProg : Program := .ofWords sampleBase (words .minimalPre).toList
private def sampleData (p : Lantern.Reference.Address) : BitVec 8 :=
  if p = 0x2000001 then 128 else
  if p = 0x2001139 then 64 else
  if p = 0x2001129 then 64 else
  if p = 0x2011000 then 8 else
  0
private def sampleMem : Arm64.Memory := {
  cells := fun p => if sampleBase.toNat ≤ p.toNat ∧ p.toNat < sampleBase.toNat + 252 then
    some (some Perm.rx, (sampleProg).code[(p - sampleBase).toNat]!)
    else some (some Perm.rw, sampleData p)
}
private def sampleEnv : Env := {
  state := {
    pc := sampleBase
    sp := 0x3000000
    regs := (((RegFile.empty.write 0 (addr sampleArgs.state)).write 1 (addr sampleArgs.config)).write 2
      (addr sampleArgs.scratch)).write 3 (addr sampleArgs.out)
    mem := (sampleMem)
    status := .Running
  }
  prog := (sampleProg)
  base := sampleBase
  textBytes := 252
  calleeName := fun _ => ""
  mkEvent := event
  stackBytes := 0
  entryOffset := 0
}

private theorem sampleLoaded : (sampleProg).CodeLoaded (sampleMem) := by
  unfold Program.CodeLoaded
  refine ⟨by decide, by decide, ?_⟩
  intro i hi
  change i < 252 at hi
  have hp : (sampleBase + addr i).toNat = 0x37b040 + i := by
    rw [BitVec.toNat_add, BitVec.toNat_ofNat, show sampleBase.toNat = 0x37b040 from rfl,
      Nat.mod_eq_of_lt (by omega : i < 2 ^ 64), Nat.mod_eq_of_lt (by omega)]
  have hi' : (sampleBase + addr i - sampleBase).toNat = i := by
    rw [show sampleBase + addr i - sampleBase = addr i by bv_omega]
    rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]
  have hc : (sampleMem).cells (sampleBase + addr i) = some (some Perm.rx, (sampleProg).code[i]) := by
    simp only [sampleMem, hp, show sampleBase.toNat = 0x37b040 from rfl, hi']
    rw [ite_eq_left (by omega : 0x37b040 ≤ 0x37b040 + i ∧ 0x37b040 + i < 0x37b040 + 252),
      getElem!_pos (sampleProg).code i hi]
  change (sampleMem).read8 (sampleBase + addr i) = _ ∧ (sampleMem).perm (sampleBase + addr i) = some Perm.rx ∧
    (sampleMem).isLazyFree (sampleBase + addr i) = false
  simp [Arm64.Memory.read8, Arm64.Memory.perm, Arm64.Memory.isLazyFree, hc] <;> exact ⟨rfl, rfl⟩

private theorem samplePerm (q : Lantern.Reference.Address) (hq : 0x37b040 + 252 ≤ q.toNat) :
    (sampleMem).canRead q 1 = true ∧ (sampleMem).canWrite q 1 = true := by
  have hc : (sampleMem).cells q = some (some Perm.rw, sampleData q) := by
    change (if 0x37b040 ≤ q.toNat ∧ q.toNat < 0x37b040 + 252 then _ else _) = _
    rw [ite_eq_right (by omega : ¬(0x37b040 ≤ q.toNat ∧ q.toNat < 0x37b040 + 252))]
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
      | 0 | 1 | 2 | 3 => rfl
      | _ + 4 => change _ < 4 at hi; omega
    · intro q hq
      change 0x3000000 - 0 ≤ q.toNat ∧ q.toNat < 0x3000000 at hq
      omega
    · intro q hq h
      change Writable sampleArgs q at hq
      have hw : Within 0x2012000 8 q := by
        rcases hq with h|⟨i,hi,_⟩
        · exact h
        · change i < 0 at hi;omega
      unfold Within at hw
      change 0x37b040 ≤ q.toNat ∧ q.toNat < 0x37b040 + 252 at h
      omega
    · intro q hq
      change 0x3000000 - 0 ≤ q.toNat ∧ q.toNat < 0x3000000 at hq
      omega
    · intro q hq
      change Within 0x2000000 0x8000 q at hq
      unfold Within at hq
      exact ((samplePerm) q (by omega)).1
    · intro q hq
      change Writable sampleArgs q at hq
      have hw : Within 0x2012000 8 q := by
        rcases hq with h|⟨i,hi,_⟩
        · exact h
        · change i < 0 at hi;omega
      unfold Within at hw
      exact (samplePerm) q (by omega)

end Lantern.Proofs.ARM64.lantern_process_effective_balance_updates

namespace Lantern.ARM64.lantern_process_effective_balance_updates

abbrev machine := Lantern.Proofs.ARM64.lantern_process_effective_balance_updates.machine
abbrev stepBound := Lantern.Proofs.ARM64.lantern_process_effective_balance_updates.stepBound

theorem equal : Lantern.Reference.ProcessEffectiveBalanceUpdates.spec.Equal .arm64 stepBound machine :=
  Lantern.Proofs.ARM64.lantern_process_effective_balance_updates.equal

theorem publicTrace : Lantern.Reference.ProcessEffectiveBalanceUpdates.spec.PublicTrace machine :=
  Lantern.Proofs.ARM64.lantern_process_effective_balance_updates.publicTrace

theorem nonVacuity : ∃ e m a, Lantern.Reference.ProcessEffectiveBalanceUpdates.spec.entry m a ∧ machine.admissible e m a :=
  Lantern.Proofs.ARM64.lantern_process_effective_balance_updates.nonVacuity

theorem controlTrace : Lantern.Proofs.ARM64.lantern_process_effective_balance_updates.ControlTrace :=
  Lantern.Proofs.ARM64.lantern_process_effective_balance_updates.controlTrace

end Lantern.ARM64.lantern_process_effective_balance_updates
