import LanternProofs.ARM64.lantern_seen_size.TailOps
import LanternProofs.ARM64.lantern_store_size.Execution
import LanternReference.GetMaxPayloadGasLimit
import LanternProofs.IsValidSwitchToCompoundingRequest
import LanternModels.ARM64.lantern_is_valid_switch_to_compounding_requestImage
import LanternProofs.ARM64.lantern_app_store_slot.Loop

namespace Lantern.Proofs.ARM64.lantern_is_valid_switch_to_compounding_request

open Arm64 Lantern.Contract Lantern.Models Lantern.Models.ARM64
open Lantern.Reference Lantern.Reference.IsValidSwitchToCompoundingRequest
open Lantern.Proofs.ARM64.Contract Lantern.Proofs.ARM64.Helpers Lantern.Proofs.ARM64.Helpers.Mem
open Lantern.Proofs.ARM64.lantern_app_store_slot
  (r get put load movZ regOp retInst event loadStep movZStep immOp subResult cmpStep subC subZ addRegStep subRegStep retStep
    getPutSame getPutOther getNext getPc pcAt advancePcAt pcForward)

set_option linter.unusedSimpArgs false
set_option maxHeartbeats 1500000
set_option maxRecDepth 6144

private abbrev contract := spec

abbrev stepBound (_ : Lantern.Reference.Memory) (a : Args) := 100+53*a.count

def words (p : Shape) := match p with
  | .mainnet => lantern_is_valid_switch_to_compounding_request.words0
  | .minimal => lantern_is_valid_switch_to_compounding_request.words1

def lengthOf (_ : Shape) := 150

private abbrev field (dst base : Nat) (off : BitVec 64) : Instr :=
  .ldr .W64 .X64 false (r dst) (.Offset (r base) off)

private abbrev publish (src : Reg) (base : Nat) (off : BitVec 64) : Instr :=
  .str .X64 src (.Offset (r base) off)
private abbrev high (dst n : Nat) : Instr :=
  .addSubImm .W64 .ADD (r dst) (r 0) (BitVec.ofNat 12 (n/4096)) true



private abbrev shortField (dst base : Nat) (off : BitVec 64) : Instr :=
  .ldr .W32 .W32 false (r dst) (.Offset (r base) off)

def instruction (p : Shape) : Nat → Instr
  | 0 => shortField 6 1 20
  | 1 => shortField 7 1 68
  | 2 => regOp .SUBS .xzr (r 6) (r 7)
  | 3 => .bCond .NE 572
  | 4 => shortField 6 1 24
  | 5 => shortField 7 1 72
  | 6 => regOp .SUBS .xzr (r 6) (r 7)
  | 7 => .bCond .NE 556
  | 8 => shortField 6 1 28
  | 9 => shortField 7 1 76
  | 10 => regOp .SUBS .xzr (r 6) (r 7)
  | 11 => .bCond .NE 540
  | 12 => shortField 6 1 32
  | 13 => shortField 7 1 80
  | 14 => regOp .SUBS .xzr (r 6) (r 7)
  | 15 => .bCond .NE 524
  | 16 => shortField 6 1 36
  | 17 => shortField 7 1 84
  | 18 => regOp .SUBS .xzr (r 6) (r 7)
  | 19 => .bCond .NE 508
  | 20 => shortField 6 1 40
  | 21 => shortField 7 1 88
  | 22 => regOp .SUBS .xzr (r 6) (r 7)
  | 23 => .bCond .NE 492
  | 24 => shortField 6 1 44
  | 25 => shortField 7 1 92
  | 26 => regOp .SUBS .xzr (r 6) (r 7)
  | 27 => .bCond .NE 476
  | 28 => shortField 6 1 48
  | 29 => shortField 7 1 96
  | 30 => regOp .SUBS .xzr (r 6) (r 7)
  | 31 => .bCond .NE 460
  | 32 => shortField 6 1 52
  | 33 => shortField 7 1 100
  | 34 => regOp .SUBS .xzr (r 6) (r 7)
  | 35 => .bCond .NE 444
  | 36 => shortField 6 1 56
  | 37 => shortField 7 1 104
  | 38 => regOp .SUBS .xzr (r 6) (r 7)
  | 39 => .bCond .NE 428
  | 40 => shortField 6 1 60
  | 41 => shortField 7 1 108
  | 42 => regOp .SUBS .xzr (r 6) (r 7)
  | 43 => .bCond .NE 412
  | 44 => shortField 6 1 64
  | 45 => shortField 7 1 112
  | 46 => regOp .SUBS .xzr (r 6) (r 7)
  | 47 => .bCond .NE 396
  | 48 => movZ 3 (BitVec.ofNat 16 (valRef p))
  | 49 => .moveWide .W64 .MOVK (r 3) (BitVec.ofNat 16 (valRef p / 65536)) 16
  | 50 => regOp .ADD (r 3) (r 0) (r 3)
  | 51 => field 4 3 0
  | 52 => regOp .ADD (r 4) (r 0) (r 4)
  | 53 => field 5 3 8
  | 54 => movZ 9 0
  | 55 => regOp .SUBS .xzr (r 9) (r 5)
  | 56 => .bCond .CS 360
  | 57 => shortField 6 1 20
  | 58 => shortField 7 4 0
  | 59 => regOp .SUBS .xzr (r 6) (r 7)
  | 60 => .bCond .NE 332
  | 61 => shortField 6 1 24
  | 62 => shortField 7 4 4
  | 63 => regOp .SUBS .xzr (r 6) (r 7)
  | 64 => .bCond .NE 316
  | 65 => shortField 6 1 28
  | 66 => shortField 7 4 8
  | 67 => regOp .SUBS .xzr (r 6) (r 7)
  | 68 => .bCond .NE 300
  | 69 => shortField 6 1 32
  | 70 => shortField 7 4 12
  | 71 => regOp .SUBS .xzr (r 6) (r 7)
  | 72 => .bCond .NE 284
  | 73 => shortField 6 1 36
  | 74 => shortField 7 4 16
  | 75 => regOp .SUBS .xzr (r 6) (r 7)
  | 76 => .bCond .NE 268
  | 77 => shortField 6 1 40
  | 78 => shortField 7 4 20
  | 79 => regOp .SUBS .xzr (r 6) (r 7)
  | 80 => .bCond .NE 252
  | 81 => shortField 6 1 44
  | 82 => shortField 7 4 24
  | 83 => regOp .SUBS .xzr (r 6) (r 7)
  | 84 => .bCond .NE 236
  | 85 => shortField 6 1 48
  | 86 => shortField 7 4 28
  | 87 => regOp .SUBS .xzr (r 6) (r 7)
  | 88 => .bCond .NE 220
  | 89 => shortField 6 1 52
  | 90 => shortField 7 4 32
  | 91 => regOp .SUBS .xzr (r 6) (r 7)
  | 92 => .bCond .NE 204
  | 93 => shortField 6 1 56
  | 94 => shortField 7 4 36
  | 95 => regOp .SUBS .xzr (r 6) (r 7)
  | 96 => .bCond .NE 188
  | 97 => shortField 6 1 60
  | 98 => shortField 7 4 40
  | 99 => regOp .SUBS .xzr (r 6) (r 7)
  | 100 => .bCond .NE 172
  | 101 => shortField 6 1 64
  | 102 => shortField 7 4 44
  | 103 => regOp .SUBS .xzr (r 6) (r 7)
  | 104 => .bCond .NE 156
  | 105 => field 6 4 48
  | 106 => .logicalImm .W64 .AND (r 6) (r 6) 255
  | 107 => movZ 7 1
  | 108 => regOp .SUBS .xzr (r 6) (r 7)
  | 109 => .bCond .NE 148
  | 110 => shortField 6 1 0
  | 111 => shortField 7 4 60
  | 112 => regOp .SUBS .xzr (r 6) (r 7)
  | 113 => .bCond .NE 132
  | 114 => shortField 6 1 4
  | 115 => shortField 7 4 64
  | 116 => regOp .SUBS .xzr (r 6) (r 7)
  | 117 => .bCond .NE 116
  | 118 => shortField 6 1 8
  | 119 => shortField 7 4 68
  | 120 => regOp .SUBS .xzr (r 6) (r 7)
  | 121 => .bCond .NE 100
  | 122 => shortField 6 1 12
  | 123 => shortField 7 4 72
  | 124 => regOp .SUBS .xzr (r 6) (r 7)
  | 125 => .bCond .NE 84
  | 126 => shortField 6 1 16
  | 127 => shortField 7 4 76
  | 128 => regOp .SUBS .xzr (r 6) (r 7)
  | 129 => .bCond .NE 68
  | 130 => field 6 0 48
  | 131 => .bitfield .W64 .UBFM (r 6) (r 6) (log2SlotsPerEpoch p) 63
  | 132 => field 7 4 104
  | 133 => regOp .SUBS .xzr (r 6) (r 7)
  | 134 => .bCond .CC 48
  | 135 => field 6 4 112
  | 136 => .moveWide .W64 .MOVN (r 7) 0 0
  | 137 => regOp .SUBS .xzr (r 6) (r 7)
  | 138 => .bCond .NE 32
  | 139 => movZ 6 1
  | 140 => publish (r 6) 2 0
  | 141 => movZ 0 0
  | 142 => retInst
  | 143 => immOp .ADD 4 4 128
  | 144 => immOp .ADD 9 9 1
  | 145 => .b (-360)
  | 146 => movZ 6 0
  | 147 => publish (r 6) 2 0
  | 148 => movZ 0 0
  | 149 => retInst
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


private theorem canRead4_of_canRead1 (m : Arm64.Memory) (base : BitVec 64)
    (h : ∀ j < 4, m.canRead (base + BitVec.ofNat 64 j) 1 = true) :
    m.canRead base 4 = true := by
  simp only [Arm64.Memory.canRead, Bool.and_eq_true]
  refine ⟨allPerm_of_forall 4 fun j hj => ?_, allNoLazyFree_of_canRead1 4 h⟩
  have hj1 := h j hj
  simp only [Arm64.Memory.canRead, Arm64.Memory.allPerm, Bool.and_eq_true, Bool.and_true] at hj1
  exact hj1.1

private theorem read32_toNat_eq_u32At (mem : Arm64.Memory) (m : Lantern.Reference.Memory)
    (hm : ∀ p, mem.read8 p = m p) (a : Nat) :
    (mem.read32 (addr a)).toNat = u32At m a := by
  have hAddr : ∀ j : Nat, addr a + BitVec.ofNat 64 j = addr (a + j) := fun j => by
    apply BitVec.eq_of_toNat_eq
    simp [addr, BitVec.toNat_add, Nat.mod_add_mod]
  have hb : ∀ j : Nat, (mem.read8 (addr a + BitVec.ofNat 64 j)).toNat = (byteAt m (a + j)).toNat :=
    fun j => by rw [hAddr j, hm, byteAt, UInt8.toNat_toBitVec]
  simp only [Arm64.Memory.read32, u32At, readLE]
  rw [bv8_append_toNat,bv8_append_toNat,bv8_append_toNat]
  have b0 := hb 0; have b1 := hb 1; have b2 := hb 2; have b3 := hb 3
  simp only [Nat.add_zero] at b0
  simp only [Nat.add_assoc, Nat.reduceAdd, b0, b1, b2, b3]
  omega


private theorem loadShort (p : Program) (s : State) (dst base : Nat) (off : BitVec 64)
    (hc : s.mem.canRead (get s base + off) 4 = true) :
    p.evalInst (shortField dst base off) s =
      (put s dst ((s.mem.read32 (get s base + off)).zeroExtend 64)).advancePC := by
  change s.mem.canRead (s.readReg64 (.gpr (BitVec.ofNat 5 base)) + off) 4 = true at hc
  simp [Program.evalInst,execInstWithSvc,shortField,execLdr,checkAddrSPAligned,checkRegSPAligned,
    evalAddrMode,AddrMode.baseReg,MemWidth.bytes,Memory.readSized,argReg,hc,State.writeReg,put,
    BitVec.zeroExtend,BitVec.setWidth_setWidth_of_le]
  <;> rfl

def shortLog (e : Env) (i p : Nat) : Event :=
  ⟨pcAt e i,e.state.sp,[⟨false,addr p,4⟩],none⟩



private theorem uintShort (b : Arm64.Memory) (p : Nat) :
    (b.read32 (addr p)).zeroExtend 64 = addr (u32At b.read8 p) := by
  apply BitVec.eq_of_toNat_eq
  rw [BitVec.toNat_setWidth,read32_toNat_eq_u32At _ b.read8 (fun _ => rfl),BitVec.toNat_ofNat]

private theorem shortStep {e : Env} {m : Lantern.Reference.Memory} {a : Args}
    (ha : admitted e m a) {s : State} {i : Nat} (h : Ready e a i s)
    (dst base off p : Nat) (small : dst < 18)
    (hi : i < lengthOf (shape a)) (op : instruction (shape a) i = shortField dst base (addr off))
    (loc : get s base + addr off = addr p)
    (permit : ∀ j : Nat, j < 4 → Readable a (addr p + addr j)) :
    let b := (put s dst (addr (u32At s.mem.read8 p))).advancePC
    Fragment e s b (shortLog e i p) ∧ Ready e a (i+1) b := by
  intro b
  have perm : s.mem.canRead (get s base + addr off) 4 = true := by
    rw [loc]
    apply canRead_of_perm_mono h.mem.perm h.mem.lazyOk
    exact canRead4_of_canRead1 _ _ (fun j hj => ha.2.readPerm _ (permit j hj))
  constructor
  · apply one (i := ⟨i,hi⟩) ha.1 h.mem.loaded h.running h.pc
    all_goals simp only [op]
    · rfl
    · rfl
    · rw [loadShort _ _ _ _ _ perm,loc,uintShort]
    · exact Event.mk.injEq .. |>.mpr ⟨h.pc,h.sp,congrArg (fun p => [DataAccess.mk false p 4]) loc,rfl⟩
  · refine ⟨advancePcAt (s := put s dst _) h.pc,h.running,h.mem,h.sp,h.fp,?_⟩
    · intro j lo up
      simp only [b,getNext,getPutOther _ _ _ _ (apartReg lo up (show dst < 18 by omega)),h.saved j lo up]


private theorem finish141 {e : Env} {a : Args} {m : Lantern.Reference.Memory}
    (ha : admitted e m a) (b : State) (h : Ready e a 141 b)
    (ok : Post m a 0 b.mem.read8) : Runs e m a b [quiet e 141, quiet e 142] := by
  have pc := h.pc
  have loaded : e.prog.CodeLoaded b.mem := h.mem.loaded
  let d := (put b 0 0).advancePC
  let f := d.setPC (ret e)
  have pd : d.pc = pcAt e 142 := advancePcAt (s := put b 0 0) pc
  have saved (k : Nat) (lo : 18 ≤ k) (up : k ≤ 30) : get d k = get e.state k := by
    have same : get b k = get b k := rfl
    simp only [d,getNext,getPutOther _ _ _ _ (apartReg lo up (by decide : 0 < 18)),same]
    exact h.saved k lo up
  have last : e.prog.evalInst retInst d = f := by
    rw [retStep,saved 30 (by decide) (by decide)]
    rfl
  have fetched := fetch (s := d) (i := ⟨142,by unfold lengthOf;decide⟩) ha.1 loaded pd
  rw [show instruction (shape a) 142 = retInst by rfl] at fetched
  have done := DWalk.last (s := d) (prog := e.prog) (mkEv := e.mkEvent) h.running
    fetched (by rfl) (by rw [last]; exact h.running)
  have obs : e.mkEvent retInst d = quiet e 142 := by
    rw [ha.1.mkEvent]
    exact Event.mk.injEq .. |>.mpr ⟨pd,h.sp,rfl,rfl⟩
  rw [last,obs] at done

  have third : Fragment e b d (quiet e 141) :=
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



private theorem finish148 {e : Env} {a : Args} {m : Lantern.Reference.Memory}
    (ha : admitted e m a) (b : State) (h : Ready e a 148 b)
    (ok : Post m a 0 b.mem.read8) : Runs e m a b [quiet e 148, quiet e 149] := by
  have pc := h.pc
  have loaded : e.prog.CodeLoaded b.mem := h.mem.loaded
  let d := (put b 0 0).advancePC
  let f := d.setPC (ret e)
  have pd : d.pc = pcAt e 149 := advancePcAt (s := put b 0 0) pc
  have saved (k : Nat) (lo : 18 ≤ k) (up : k ≤ 30) : get d k = get e.state k := by
    have same : get b k = get b k := rfl
    simp only [d,getNext,getPutOther _ _ _ _ (apartReg lo up (by decide : 0 < 18)),same]
    exact h.saved k lo up
  have last : e.prog.evalInst retInst d = f := by
    rw [retStep,saved 30 (by decide) (by decide)]
    rfl
  have fetched := fetch (s := d) (i := ⟨149,by unfold lengthOf;decide⟩) ha.1 loaded pd
  rw [show instruction (shape a) 149 = retInst by rfl] at fetched
  have done := DWalk.last (s := d) (prog := e.prog) (mkEv := e.mkEvent) h.running
    fetched (by rfl) (by rw [last]; exact h.running)
  have obs : e.mkEvent retInst d = quiet e 149 := by
    rw [ha.1.mkEvent]
    exact Event.mk.injEq .. |>.mpr ⟨pd,h.sp,rfl,rfl⟩
  rw [last,obs] at done

  have third : Fragment e b d (quiet e 148) :=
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




private structure Kept (s t : State) : Prop where
  mem : t.mem = s.mem
  reg : ∀ j, BitVec.ofNat 5 j ≠ BitVec.ofNat 5 6 → BitVec.ofNat 5 j ≠ BitVec.ofNat 5 7 → get t j = get s j

private theorem Kept.trans {s t u : State} (h : Kept s t) (g : Kept t u) : Kept s u :=
  ⟨g.mem.trans h.mem,fun j a b => (g.reg j a b).trans (h.reg j a b)⟩

def compareLog (e : Env) (m : Lantern.Reference.Memory) (yes no : List Event) :
    Nat → Nat → Nat → Nat → List Event
  | 0, _, _, _ => yes
  | n+1, k, x, y =>
    shortLog e k x :: shortLog e (k+1) y :: quiet e (k+2) :: quiet e (k+3) ::
      (if u32At m x = u32At m y then compareLog e m yes no n (k+4) (x+4) (y+4) else no)

/-- The branch displacement is measured from the comparison's last instruction. -/
private def Blocks (p : Shape) (base dst : Nat) : Nat → Nat → Nat → Nat → Prop
  | 0, _, _, _ => True
  | n+1, k, l, rgt =>
    k+3 < lengthOf p ∧ k+3 ≤ dst ∧
    instruction p k = shortField 6 1 (addr l) ∧
    instruction p (k+1) = shortField 7 base (addr rgt) ∧
    instruction p (k+2) = regOp .SUBS .xzr (r 6) (r 7) ∧
    instruction p (k+3) = .bCond .NE (addr (4*dst-4*(k+3))) ∧
    Blocks p base dst n (k+4) (l+4) (rgt+4)

private theorem compareWords {e : Env} {a : Args} {m : Lantern.Reference.Memory}
    (ha : admitted e m a) {base dst : Nat} (br : base = 1 ∨ base = 4)
    (yes no : List Event) (n k l rgt x y : Nat) (s : State)
    (blocks : Blocks (shape a) base dst n k l rgt)
    (h : Ready e a k s) (mem : s.mem.read8 = m)
    (left : get s 1 + addr l = addr x) (right : get s base + addr rgt = addr y)
    (px : ∀ j < 4*n, Readable a (addr x+addr j)) (py : ∀ j < 4*n, Readable a (addr y+addr j))
    (ok : ∀ t, Ready e a (k+4*n) t → Kept s t → same m x y (4*n) → Runs e m a t yes)
    (bad : ∀ t, Ready e a dst t → Kept s t → ¬same m x y (4*n) → Runs e m a t no) :
    Runs e m a s (compareLog e m yes no n k x y) := by
  induction n generalizing k l rgt x y s with
  | zero => exact ok s h ⟨rfl,fun _ _ _ => rfl⟩ rfl
  | succ n ih =>
    rw [Blocks] at blocks
    obtain ⟨bound,forward,op0,op1,op2,op3,tail⟩ := blocks
    obtain ⟨step0,h1⟩ := shortStep ha h 6 1 l x (by decide) (by omega) op0 left
      (fun j hj => px j (by omega))
    rw [mem] at step0 h1
    let s1 := (put s 6 (addr (u32At m x))).advancePC
    have src : get s1 base = get s base := by
      simp only [s1,getNext,getPutOther _ _ _ _ (show BitVec.ofNat 5 base ≠ BitVec.ofNat 5 6 by rcases br with rfl|rfl <;> decide)]
    obtain ⟨step1,h2⟩ := shortStep ha (s := s1) h1 7 base rgt y (by decide) (by omega)
      op1 (by rw [src,right]) (fun j hj => py j (by omega))
    have mm : s1.mem.read8 = m := mem
    rw [mm] at step1 h2
    let s2 := (put s1 7 (addr (u32At m y))).advancePC
    let flags := (AddWithCarry64 (addr (u32At m x)) (~~~addr (u32At m y)) true).2
    let s3 := (s2.setPState flags).advancePC
    have step2 : Fragment e s2 s3 (quiet e (k+2)) :=
      single ha.1 h2.mem.loaded h2.running h2.pc (by omega) _ op2 rfl rfl
        (by rw [cmpStep];rfl) (Event.mk.injEq .. |>.mpr ⟨h2.pc,h2.sp,rfl,rfl⟩)
    have h3 : Ready e a (k+3) s3 := h2.flags flags
    have kept : Kept s s3 := by
      refine ⟨rfl,fun j a b => ?_⟩
      simp only [s3,s2,s1,getPS,getNext,getPutOther _ _ _ _ a,getPutOther _ _ _ _ b]
    let off := addr (4*dst-4*(k+3))
    let fail := s3.setPC (s3.pc+off)
    have step3 : Fragment e s3 (if u32At m x = u32At m y then s3.advancePC else fail)
        (quiet e (k+3)) := by
      apply single ha.1 h3.mem.loaded h3.running h3.pc bound _ op3 rfl rfl
      · change (if ConditionHolds .NE flags then fail else s3.advancePC) = _
        have := small m x
        have := small m y
        unfold flags
        simp only [condNE,decide_eq_true_eq,ne_eq,natEq _ _ (by omega : u32At m x < 2^64)
          (by omega : u32At m y < 2^64),ite_not]
      · exact Event.mk.injEq .. |>.mpr ⟨h3.pc,h3.sp,rfl,rfl⟩
    have eq : same m x y (4*(n+1)) ↔ u32At m x = u32At m y ∧ same m (x+4) (y+4) (4*n) := by
      rw [show 4*(n+1) = 4+4*n by omega];exact splitBytes m x y 4 (4*n)
    rw [compareLog]
    by_cases hit : u32At m x = u32At m y
    · rw [ite_eq_left hit] at step3 ⊢
      have stay : Kept s s3.advancePC := ⟨kept.mem,kept.reg⟩
      have bump (v : BitVec 64) (u w : Nat) (p : v + addr u = addr w) :
          v + addr (u+4) = addr (w+4) := by
        unfold addr at *
        rw [BitVec.ofNat_add,← BitVec.add_assoc,p,← BitVec.ofNat_add]
      have rest := ih (k+4) (l+4) (rgt+4) (x+4) (y+4) s3.advancePC tail h3.follow mem
        (bump _ _ _ (by rw [stay.reg 1 (by decide) (by decide),left]))
        (bump _ _ _ (by rw [stay.reg base (by rcases br with rfl|rfl <;> decide) (by rcases br with rfl|rfl <;> decide),right]))
        (fun j hj => by unfold addr;rw [BitVec.ofNat_add,BitVec.add_assoc,← BitVec.ofNat_add];exact px _ (by omega))
        (fun j hj => by unfold addr;rw [BitVec.ofNat_add,BitVec.add_assoc,← BitVec.ofNat_add];exact py _ (by omega))
        (fun t ht st ht' => ok t (by rw [show k+4*(n+1) = k+4+4*n by omega];exact ht)
          (stay.trans st) (eq.mpr ⟨hit,ht'⟩))
        (fun t ht st ht' => bad t ht (stay.trans st) (fun a => ht' (eq.mp a).2))
      obtain ⟨f,walk,post⟩ := rest
      exact ⟨f,step0 _ _ (step1 _ _ (step2 _ _ (step3 _ _ walk))),post⟩
    · rw [ite_eq_right hit] at step3 ⊢
      have jump : Ready e a dst fail := h3.jump off (by
        unfold off;rw [← BitVec.ofNat_add,Nat.add_sub_of_le (by omega)])
      obtain ⟨f,walk,post⟩ := bad fail jump ⟨kept.mem,kept.reg⟩ (fun a => hit (eq.mp a).1)
      exact ⟨f,step0 _ _ (step1 _ _ (step2 _ _ (step3 _ _ walk))),post⟩

private theorem gateBlocks (p : Shape) : Blocks p 1 146 12 0 20 68 := by
  exact ⟨by unfold lengthOf;decide,by decide,rfl,rfl,rfl,rfl,⟨by unfold lengthOf;decide,by decide,rfl,rfl,rfl,rfl,⟨by unfold lengthOf;decide,by decide,rfl,rfl,rfl,rfl,⟨by unfold lengthOf;decide,by decide,rfl,rfl,rfl,rfl,⟨by unfold lengthOf;decide,by decide,rfl,rfl,rfl,rfl,⟨by unfold lengthOf;decide,by decide,rfl,rfl,rfl,rfl,⟨by unfold lengthOf;decide,by decide,rfl,rfl,rfl,rfl,⟨by unfold lengthOf;decide,by decide,rfl,rfl,rfl,rfl,⟨by unfold lengthOf;decide,by decide,rfl,rfl,rfl,rfl,⟨by unfold lengthOf;decide,by decide,rfl,rfl,rfl,rfl,⟨by unfold lengthOf;decide,by decide,rfl,rfl,rfl,rfl,⟨by unfold lengthOf;decide,by decide,rfl,rfl,rfl,rfl,trivial⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩

private theorem hitBlocks (p : Shape) : Blocks p 4 143 12 57 20 0 := by
  exact ⟨by unfold lengthOf;decide,by decide,rfl,rfl,rfl,rfl,⟨by unfold lengthOf;decide,by decide,rfl,rfl,rfl,rfl,⟨by unfold lengthOf;decide,by decide,rfl,rfl,rfl,rfl,⟨by unfold lengthOf;decide,by decide,rfl,rfl,rfl,rfl,⟨by unfold lengthOf;decide,by decide,rfl,rfl,rfl,rfl,⟨by unfold lengthOf;decide,by decide,rfl,rfl,rfl,rfl,⟨by unfold lengthOf;decide,by decide,rfl,rfl,rfl,rfl,⟨by unfold lengthOf;decide,by decide,rfl,rfl,rfl,rfl,⟨by unfold lengthOf;decide,by decide,rfl,rfl,rfl,rfl,⟨by unfold lengthOf;decide,by decide,rfl,rfl,rfl,rfl,⟨by unfold lengthOf;decide,by decide,rfl,rfl,rfl,rfl,⟨by unfold lengthOf;decide,by decide,rfl,rfl,rfl,rfl,trivial⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩

private theorem addressBlocks (p : Shape) : Blocks p 4 146 5 110 0 60 := by
  exact ⟨by unfold lengthOf;decide,by decide,rfl,rfl,rfl,rfl,⟨by unfold lengthOf;decide,by decide,rfl,rfl,rfl,rfl,⟨by unfold lengthOf;decide,by decide,rfl,rfl,rfl,rfl,⟨by unfold lengthOf;decide,by decide,rfl,rfl,rfl,rfl,⟨by unfold lengthOf;decide,by decide,rfl,rfl,rfl,rfl,trivial⟩⟩⟩⟩⟩


def noLog (e : Env) (a : Args) := quiet e 146 :: writeLog e 147 (a.out) :: quiet e 148 :: quiet e 149 :: []
def yesLog (e : Env) (a : Args) := quiet e 139 :: writeLog e 140 (a.out) :: quiet e 141 :: quiet e 142 :: []
def exitLog (e : Env) (m : Lantern.Reference.Memory) (a : Args) (i : Nat) :=
  readLog e 135 (cursor a i+112) :: quiet e 136 :: quiet e 137 :: quiet e 138 ::
  (if u64At m (cursor a i+112) = 2^64-1 then yesLog e a else noLog e a)
def activeLog (e : Env) (m : Lantern.Reference.Memory) (a : Args) (i : Nat) :=
  readLog e 130 (a.state+48) :: quiet e 131 :: readLog e 132 (cursor a i+104) :: quiet e 133 :: quiet e 134 ::
  (if current a < u64At m (cursor a i+104) then noLog e a else exitLog e m a i)
def checkLog (e : Env) (m : Lantern.Reference.Memory) (a : Args) (i : Nat) :=
  readLog e 105 (cursor a i+48) :: quiet e 106 :: quiet e 107 :: quiet e 108 :: quiet e 109 ::
  (if u8At m (cursor a i+48) = 1 then
    compareLog e m (activeLog e m a i) (noLog e a) 5 110 a.request (cursor a i+60)
   else noLog e a)
def advanceLog (e : Env) (tail : List Event) := quiet e 143 :: quiet e 144 :: quiet e 145 :: tail
def loopLog (e : Env) (m : Lantern.Reference.Memory) (a : Args) (i : Nat) : Nat → List Event
  | 0 => quiet e 55 :: quiet e 56 :: noLog e a
  | n+1 => quiet e 55 :: quiet e 56 :: compareLog e m (checkLog e m a i)
      (advanceLog e (loopLog e m a (i+1) n)) 12 57 (a.request+20) (cursor a i)
def startLog (e : Env) (m : Lantern.Reference.Memory) (a : Args) :=
  quiet e 48 :: quiet e 49 :: quiet e 50 :: readLog e 51 (headAt a) :: quiet e 52 :: readLog e 53 (headAt a+8) :: quiet e 54 :: loopLog e m a 0 a.count
def footprint (e : Env) (m : Lantern.Reference.Memory) (a : Args) :=
  compareLog e m (startLog e m a) (noLog e a) 12 0 (a.request+20) (a.request+68)

private theorem reject {e : Env} {a : Args} {m : Lantern.Reference.Memory}
    (he : Entry m a) (ha : admitted e m a) (s146 : State) (H146 : Ready e a 146 s146)
    (mem : s146.mem.read8 = m) (x2 : get s146 2 = addr a.out)
    (ok : Answer m a false) : Runs e m a s146 (noLog e a) := by
  let s147 := (put s146 6 (0)).advancePC
  obtain ⟨step146,H147⟩ := logicalStep ha (s := s146) H146 6 (0)
    (by decide) (by unfold lengthOf;decide) (movZ 6 0) rfl (movZStep e.prog s146 6 0)
    (Event.mk.injEq .. |>.mpr ⟨H146.pc,H146.sp,rfl,rfl⟩) rfl rfl
  obtain ⟨t,step147,ht,hw,_⟩ := storeNext ha (s := s147) H147 (r 6) 2 0 a.out 0
    (by unfold lengthOf;decide) rfl (by have ptr : get s147 2 = addr a.out := x2;rw [ptr,← BitVec.ofNat_add];rfl)
    rfl (by decide) he.outFit (fun _ h => h)
  have sameMem : s147.mem.read8 = m := mem
  rw [sameMem] at hw
  have rest := finish148 ha t ht (finish ok hw)
  obtain ⟨f,walk,post⟩ := rest
  exact ⟨f,step146 _ _ (step147 _ _ (walk)),post⟩
private theorem accept {e : Env} {a : Args} {m : Lantern.Reference.Memory}
    (he : Entry m a) (ha : admitted e m a) (s139 : State) (H139 : Ready e a 139 s139)
    (mem : s139.mem.read8 = m) (x2 : get s139 2 = addr a.out)
    (ok : Answer m a true) : Runs e m a s139 (yesLog e a) := by
  let s140 := (put s139 6 (1)).advancePC
  obtain ⟨step139,H140⟩ := logicalStep ha (s := s139) H139 6 (1)
    (by decide) (by unfold lengthOf;decide) (movZ 6 1) rfl (movZStep e.prog s139 6 1)
    (Event.mk.injEq .. |>.mpr ⟨H139.pc,H139.sp,rfl,rfl⟩) rfl rfl
  obtain ⟨t,step140,ht,hw,_⟩ := storeNext ha (s := s140) H140 (r 6) 2 0 a.out 1
    (by unfold lengthOf;decide) rfl (by have ptr : get s140 2 = addr a.out := x2;rw [ptr,← BitVec.ofNat_add];rfl)
    rfl (by decide) he.outFit (fun _ h => h)
  have sameMem : s140.mem.read8 = m := mem
  rw [sameMem] at hw
  have rest := finish141 ha t ht (finish ok hw)
  obtain ⟨f,walk,post⟩ := rest
  exact ⟨f,step139 _ _ (step140 _ _ (walk)),post⟩

private theorem exitTest {e : Env} {a : Args} {m : Lantern.Reference.Memory} {i : Nat}
    (he : Entry m a) (ha : admitted e m a) (hi : i < a.count)
    (s135 : State) (H135 : Ready e a 135 s135) (mem : s135.mem.read8 = m)
    (x2 : get s135 2 = addr (a.out))
    (x4 : get s135 4 = addr (cursor a i))
    (ans : Answer m a (decide (valid m a i)))
    (prefixOk : u8At m (cursor a i+48) = 1) (ad : same m a.request (cursor a i+60) 20)
    (act : u64At m (cursor a i+104) ≤ current a) :
    Runs e m a s135 (exitLog e m a i) := by
  have hb := he.bounds
  have hc := he.range hi
  obtain ⟨step135,H136⟩ := readStep ha (s := s135) H135 6 4 112 (cursor a i+112)
    (by decide) (by unfold lengthOf;decide) rfl (by have src : get s135 4 = addr (cursor a i) := x4;rw [src,← BitVec.ofNat_add]) (fun j hj => (by left;rw [← BitVec.ofNat_add];unfold Within;rw [BitVec.toNat_ofNat,Nat.mod_eq_of_lt (by omega)];omega))
  have val135 : u64At s135.mem.read8 (cursor a i+112) = u64At m (cursor a i+112) := by
    change u64At s135.mem.read8 _ = _;rw [mem]
  rw [val135] at step135 H136
  let s136 := (put s135 6 (addr (u64At m (cursor a i+112)))).advancePC
  let s137 := (put s136 7 (addr (2^64-1))).advancePC
  obtain ⟨step136,H137⟩ := logicalStep ha (s := s136) H136 7 (addr (2^64-1))
    (by decide) (by unfold lengthOf;decide) (.moveWide .W64 .MOVN (r 7) 0 0) rfl (rfl)
    (Event.mk.injEq .. |>.mpr ⟨H136.pc,H136.sp,rfl,rfl⟩) rfl rfl
  let flags137 := (AddWithCarry64 (addr (u64At m (cursor a i+112))) (~~~(addr (2^64-1))) true).2
  let s138 := (s137.setPState flags137).advancePC
  have step137 : Fragment e s137 (s138) (quiet e 137) :=
    single ha.1 H137.mem.loaded H137.running H137.pc (by unfold lengthOf;decide)
      (regOp .SUBS .xzr (r 6) (r 7)) rfl rfl rfl (by
        rw [cmpStep,show get s137 6 = addr (u64At m (cursor a i+112)) from rfl,show get s137 7 = addr (2^64-1) from rfl] <;> rfl) (Event.mk.injEq .. |>.mpr ⟨H137.pc,H137.sp,rfl,rfl⟩)
  have H138 := H137.flags flags137
  have step138 : Fragment e s138 (if u64At m (cursor a i+112) = 2^64-1 then s138.advancePC else s138.setPC (s138.pc+32)) (quiet e 138) :=
    single ha.1 H138.mem.loaded H138.running H138.pc (by unfold lengthOf;decide)
      (.bCond .NE 32) rfl rfl rfl (by
        change (if ConditionHolds .NE flags137 then s138.setPC (s138.pc+32) else s138.advancePC) = _
        unfold flags137
        simp only [condNE,decide_eq_true_eq,ne_eq,natEq _ _ (show (u64At m (cursor a i+112)) < 2^64 from u64At_lt _ _)
          (show (2^64-1) < 2^64 from by omega),ite_not]) (Event.mk.injEq .. |>.mpr ⟨H138.pc,H138.sp,rfl,rfl⟩)
  have rest : Runs e m a (if u64At m (cursor a i+112) = 2^64-1 then s138.advancePC else s138.setPC (s138.pc+32))
      (if u64At m (cursor a i+112) = 2^64-1 then yesLog e a else noLog e a) := by
    by_cases h : u64At m (cursor a i+112) = 2^64-1
    · rw [ite_eq_left h,ite_eq_left h]
      have ok : valid m a i := ⟨prefixOk,ad,act,h⟩
      rw [decide_eq_true ok] at ans
      exact accept he ha _ H138.follow mem x2 ans
    · rw [ite_eq_right h,ite_eq_right h]
      exact reject he ha _ (H138.jump (j := 146) 32 (by decide)) mem x2 (by have dec : decide (valid m a i) = false := decide_eq_false (by intro hv;exact h hv.2.2.2);rw [dec] at ans;exact ans)
  obtain ⟨f,walk,post⟩ := rest
  exact ⟨f,step135 _ _ (step136 _ _ (step137 _ _ (step138 _ _ (walk)))),post⟩

private theorem activeTest {e : Env} {a : Args} {m : Lantern.Reference.Memory} {i : Nat}
    (he : Entry m a) (ha : admitted e m a) (hi : i < a.count)
    (s130 : State) (H130 : Ready e a 130 s130) (mem : s130.mem.read8 = m)
    (x0 : get s130 0 = addr (a.state))
    (x2 : get s130 2 = addr (a.out))
    (x4 : get s130 4 = addr (cursor a i))
    (ans : Answer m a (decide (valid m a i)))
    (prefixOk : u8At m (cursor a i+48) = 1) (ad : same m a.request (cursor a i+60) 20) :
    Runs e m a s130 (activeLog e m a i) := by
  have hb := he.bounds
  have hc := he.range hi
  obtain ⟨step130,H131⟩ := readStep ha (s := s130) H130 6 0 48 (a.state+48)
    (by decide) (by unfold lengthOf;decide) rfl (by have src : get s130 0 = addr (a.state) := x0;rw [src,← BitVec.ofNat_add]) (fun j hj => (by left;rw [← BitVec.ofNat_add];unfold Within;rw [BitVec.toNat_ofNat,Nat.mod_eq_of_lt (by omega)];omega))
  have val130 : u64At s130.mem.read8 (a.state+48) = a.slot.toNat := by
    rw [mem,he.slotEq]
  rw [val130] at step130 H131
  let s131 := (put s130 6 (addr (a.slot.toNat))).advancePC
  let s132 := (put s131 6 (addr (current a))).advancePC
  obtain ⟨step131,H132⟩ := logicalStep ha (s := s131) H131 6 (addr (current a))
    (by decide) (by unfold lengthOf;decide) (.bitfield .W64 .UBFM (r 6) (r 6) (log2SlotsPerEpoch (shape a)) 63) rfl (by
      have effect : ∀ p, e.prog.evalInst (instruction p 131) s131 =
          (put s131 6 (get s131 6 >>> log2SlotsPerEpoch p)).advancePC := by
        intro p;cases p <;> rfl
      change e.prog.evalInst (instruction (shape a) 131) s131 = _
      rw [effect,show get s131 6 = addr a.slot.toNat from rfl]
      have h := epochBound a
      have ht := a.slot.toNat_lt
      have v : addr a.slot.toNat >>> log2SlotsPerEpoch (shape a) = addr (current a) := by
        rw [← BitVec.toNat_inj,BitVec.toNat_ushiftRight,BitVec.toNat_ofNat,BitVec.toNat_ofNat,
          Nat.mod_eq_of_lt ht,Nat.mod_eq_of_lt (show current a < 2^64 by omega)]
        rfl
      rw [v])
    (Event.mk.injEq .. |>.mpr ⟨H131.pc,H131.sp,rfl,rfl⟩) rfl rfl
  obtain ⟨step132,H133⟩ := readStep ha (s := s132) H132 7 4 104 (cursor a i+104)
    (by decide) (by unfold lengthOf;decide) rfl (by have src : get s132 4 = addr (cursor a i) := x4;rw [src,← BitVec.ofNat_add]) (fun j hj => (by left;rw [← BitVec.ofNat_add];unfold Within;rw [BitVec.toNat_ofNat,Nat.mod_eq_of_lt (by omega)];omega))
  have val132 : u64At s132.mem.read8 (cursor a i+104) = u64At m (cursor a i+104) := by
    change u64At s130.mem.read8 _ = _;rw [mem]
  rw [val132] at step132 H133
  let s133 := (put s132 7 (addr (u64At m (cursor a i+104)))).advancePC
  have ec := epochBound a
  let flags133 := (AddWithCarry64 (addr (current a)) (~~~(addr (u64At m (cursor a i+104)))) true).2
  let s134 := (s133.setPState flags133).advancePC
  have step133 : Fragment e s133 (s134) (quiet e 133) :=
    single ha.1 H133.mem.loaded H133.running H133.pc (by unfold lengthOf;decide)
      (regOp .SUBS .xzr (r 6) (r 7)) rfl rfl rfl (by
        rw [cmpStep,show get s133 6 = addr (current a) from rfl,show get s133 7 = addr (u64At m (cursor a i+104)) from rfl] <;> rfl) (Event.mk.injEq .. |>.mpr ⟨H133.pc,H133.sp,rfl,rfl⟩)
  have H134 := H133.flags flags133
  have step134 : Fragment e s134 (if (current a) < (u64At m (cursor a i+104)) then s134.setPC (s134.pc+48) else s134.advancePC) (quiet e 134) :=
    single ha.1 H134.mem.loaded H134.running H134.pc (by unfold lengthOf;decide)
      (.bCond .CC 48) rfl rfl rfl (by
        change (if ConditionHolds .CC flags133 then s134.setPC (s134.pc+48) else s134.advancePC) = _
        unfold flags133
        simp only [condCC,BitVec.lt_def,decide_eq_true_eq,
          BitVec.toNat_ofNat,Nat.mod_eq_of_lt (show (current a) < 2^64 from by omega),
          Nat.mod_eq_of_lt (show (u64At m (cursor a i+104)) < 2^64 from u64At_lt _ _)]) (Event.mk.injEq .. |>.mpr ⟨H134.pc,H134.sp,rfl,rfl⟩)
  have rest : Runs e m a (if current a < u64At m (cursor a i+104) then s134.setPC (s134.pc+48) else s134.advancePC)
      (if current a < u64At m (cursor a i+104) then noLog e a else exitLog e m a i) := by
    by_cases h : current a < u64At m (cursor a i+104)
    · rw [ite_eq_left h,ite_eq_left h]
      exact reject he ha _ (H134.jump (j := 146) 48 (by decide)) mem x2 (by have dec : decide (valid m a i) = false := decide_eq_false (by intro hv;exact Nat.not_lt_of_le hv.2.2.1 h);rw [dec] at ans;exact ans)
    · rw [ite_eq_right h,ite_eq_right h]
      exact exitTest he ha hi _ H134.follow mem x2 x4 ans prefixOk ad (Nat.le_of_not_lt h)
  obtain ⟨f,walk,post⟩ := rest
  exact ⟨f,step130 _ _ (step131 _ _ (step132 _ _ (step133 _ _ (step134 _ _ (walk))))),post⟩

private theorem check {e : Env} {a : Args} {m : Lantern.Reference.Memory} {i : Nat}
    (he : Entry m a) (ha : admitted e m a) (hi : i < a.count)
    (s105 : State) (H105 : Ready e a 105 s105) (mem : s105.mem.read8 = m)
    (x0 : get s105 0 = addr (a.state))
    (x1 : get s105 1 = addr (a.request))
    (x2 : get s105 2 = addr (a.out))
    (x4 : get s105 4 = addr (cursor a i))
    (ans : Answer m a (decide (valid m a i))) :
    Runs e m a s105 (checkLog e m a i) := by
  have hb := he.bounds
  have hc := he.range hi
  obtain ⟨step105,H106⟩ := readStep ha (s := s105) H105 6 4 48 (cursor a i+48)
    (by decide) (by unfold lengthOf;decide) rfl (by have src : get s105 4 = addr (cursor a i) := x4;rw [src,← BitVec.ofNat_add]) (fun j hj => (by left;rw [← BitVec.ofNat_add];unfold Within;rw [BitVec.toNat_ofNat,Nat.mod_eq_of_lt (by omega)];omega))
  have val105 : u64At s105.mem.read8 (cursor a i+48) = u64At m (cursor a i+48) := by
    change u64At s105.mem.read8 _ = _;rw [mem]
  rw [val105] at step105 H106
  let s106 := (put s105 6 (addr (u64At m (cursor a i+48)))).advancePC
  let s107 := (put s106 6 (addr (u8At m (cursor a i+48)))).advancePC
  obtain ⟨step106,H107⟩ := logicalStep ha (s := s106) H106 6 (addr (u8At m (cursor a i+48)))
    (by decide) (by unfold lengthOf;decide) (.logicalImm .W64 .AND (r 6) (r 6) 255) rfl (by
      change (put s106 6 (get s106 6 &&& 255)).advancePC = _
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
      rw [show get s106 6 = addr (u64At m (cursor a i+48)) from rfl,mask])
    (Event.mk.injEq .. |>.mpr ⟨H106.pc,H106.sp,rfl,rfl⟩) rfl rfl
  let s108 := (put s107 7 (1)).advancePC
  obtain ⟨step107,H108⟩ := logicalStep ha (s := s107) H107 7 (1)
    (by decide) (by unfold lengthOf;decide) (movZ 7 1) rfl (movZStep e.prog s107 7 1)
    (Event.mk.injEq .. |>.mpr ⟨H107.pc,H107.sp,rfl,rfl⟩) rfl rfl
  have u : u8At m (cursor a i+48) < 256 := (byteAt m _).toBitVec.isLt
  let flags108 := (AddWithCarry64 (addr (u8At m (cursor a i+48))) (~~~(addr (1))) true).2
  let s109 := (s108.setPState flags108).advancePC
  have step108 : Fragment e s108 (s109) (quiet e 108) :=
    single ha.1 H108.mem.loaded H108.running H108.pc (by unfold lengthOf;decide)
      (regOp .SUBS .xzr (r 6) (r 7)) rfl rfl rfl (by
        rw [cmpStep,show get s108 6 = addr (u8At m (cursor a i+48)) from rfl,show get s108 7 = addr (1) from rfl] <;> rfl) (Event.mk.injEq .. |>.mpr ⟨H108.pc,H108.sp,rfl,rfl⟩)
  have H109 := H108.flags flags108
  have step109 : Fragment e s109 (if u8At m (cursor a i+48) = 1 then s109.advancePC else s109.setPC (s109.pc+148)) (quiet e 109) :=
    single ha.1 H109.mem.loaded H109.running H109.pc (by unfold lengthOf;decide)
      (.bCond .NE 148) rfl rfl rfl (by
        change (if ConditionHolds .NE flags108 then s109.setPC (s109.pc+148) else s109.advancePC) = _
        unfold flags108
        simp only [condNE,decide_eq_true_eq,ne_eq,natEq _ _ (show (u8At m (cursor a i+48)) < 2^64 from by omega)
          (show (1) < 2^64 from by omega),ite_not]) (Event.mk.injEq .. |>.mpr ⟨H109.pc,H109.sp,rfl,rfl⟩)
  have rest : Runs e m a (if u8At m (cursor a i+48) = 1 then s109.advancePC else s109.setPC (s109.pc+148))
      (if u8At m (cursor a i+48) = 1 then compareLog e m (activeLog e m a i) (noLog e a) 5 110 a.request (cursor a i+60) else noLog e a) := by
    by_cases h : u8At m (cursor a i+48) = 1
    · rw [ite_eq_left h,ite_eq_left h]
      refine compareWords ha (Or.inr rfl) _ _ _ _ _ _ _ _ _ (addressBlocks (shape a))
        H109.follow mem ?_ ?_ (fun j hj => (by right;rw [← BitVec.ofNat_add];unfold Within;rw [BitVec.toNat_ofNat,Nat.mod_eq_of_lt (by omega)];omega)) (fun j hj => (by left;rw [← BitVec.ofNat_add];unfold Within;rw [BitVec.toNat_ofNat,Nat.mod_eq_of_lt (by omega)];omega)) ?_ ?_
      · have z : get s109.advancePC 1 = addr a.request := x1
        rw [z,← BitVec.ofNat_add] <;> rfl
      · have z : get s109.advancePC 4 = addr (cursor a i) := x4
        rw [z,← BitVec.ofNat_add] <;> rfl
      · intro t ht stay ad
        exact activeTest he ha hi t ht (by rw [stay.mem];exact mem)
          ((stay.reg 0 (by decide) (by decide)).trans x0) ((stay.reg 2 (by decide) (by decide)).trans x2) ((stay.reg 4 (by decide) (by decide)).trans x4) ans h ad
      · intro t ht stay no
        exact reject he ha t ht (by rw [stay.mem];exact mem) ((stay.reg 2 (by decide) (by decide)).trans x2)
          (by have dec : decide (valid m a i) = false := decide_eq_false (by intro hv;exact no hv.2.1);rw [dec] at ans;exact ans)
    · rw [ite_eq_right h,ite_eq_right h]
      exact reject he ha _ (H109.jump (j := 146) 148 (by decide)) mem x2 (by have dec : decide (valid m a i) = false := decide_eq_false (by intro hv;exact h hv.1);rw [dec] at ans;exact ans)
  obtain ⟨f,walk,post⟩ := rest
  exact ⟨f,step105 _ _ (step106 _ _ (step107 _ _ (step108 _ _ (step109 _ _ (walk))))),post⟩

private structure Loop (a : Args) (i : Nat) (s : State) : Prop where
  x0 : get s 0 = addr a.state
  x1 : get s 1 = addr a.request
  x2 : get s 2 = addr a.out
  x4 : get s 4 = addr (cursor a i)
  x5 : get s 5 = addr a.count
  x9 : get s 9 = addr i

private theorem advance {e : Env} {a : Args} {m : Lantern.Reference.Memory} {i : Nat}
    (ha : admitted e m a) (s143 : State) (H143 : Ready e a 143 s143) (mem : s143.mem.read8 = m)
    (rgs : Loop a i s143) (tail : List Event)
    (next : ∀ t, Ready e a 55 t → t.mem.read8 = m → Loop a (i+1) t → Runs e m a t tail) :
    Runs e m a s143 (advanceLog e tail) := by
  let s144 := (put s143 4 (addr (cursor a i+128))).advancePC
  obtain ⟨step143,H144⟩ := logicalStep ha (s := s143) H143 4 (addr (cursor a i+128))
    (by decide) (by unfold lengthOf;decide) (immOp .ADD 4 4 128) rfl (by
      change (put s143 4 (AddWithCarry64 (get s143 4) 128 false).1).advancePC = _
      rw [addWithCarry64_false_res,show get s143 4 = addr (cursor a i) from rgs.x4]
      change (put s143 4 (addr (cursor a i) + addr 128)).advancePC = _
      rw [← BitVec.ofNat_add])
    (Event.mk.injEq .. |>.mpr ⟨H143.pc,H143.sp,rfl,rfl⟩) rfl rfl
  let s145 := (put s144 9 (addr (i+1))).advancePC
  obtain ⟨step144,H145⟩ := logicalStep ha (s := s144) H144 9 (addr (i+1))
    (by decide) (by unfold lengthOf;decide) (immOp .ADD 9 9 1) rfl (by
      change (put s144 9 (AddWithCarry64 (get s144 9) 1 false).1).advancePC = _
      rw [addWithCarry64_false_res,show get s144 9 = addr (i) from rgs.x9]
      change (put s144 9 (addr (i) + addr 1)).advancePC = _
      rw [← BitVec.ofNat_add])
    (Event.mk.injEq .. |>.mpr ⟨H144.pc,H144.sp,rfl,rfl⟩) rfl rfl
  have step145 : Fragment e s145 (s145.setPC (s145.pc+(-360))) (quiet e 145) :=
    single ha.1 H145.mem.loaded H145.running H145.pc (by unfold lengthOf;decide)
      (.b (-360)) rfl rfl rfl (by
        rfl) (Event.mk.injEq .. |>.mpr ⟨H145.pc,H145.sp,rfl,rfl⟩)
  have eq : cursor a (i+1) = cursor a i+128 := by unfold cursor;omega
  have rest := next _ (H145.jump (-360) (by decide)) mem
    ⟨rgs.x0,rgs.x1,rgs.x2,by rw [eq];rfl,rgs.x5,rfl⟩
  obtain ⟨f,walk,post⟩ := rest
  exact ⟨f,step143 _ _ (step144 _ _ (step145 _ _ (walk))),post⟩

private theorem scan {e : Env} {a : Args} {m : Lantern.Reference.Memory}
    (he : Entry m a) (ha : admitted e m a) (n i : Nat) (total : i+n = a.count)
    (prior : Prior m a i) (s55 : State) (H55 : Ready e a 55 s55) (mem : s55.mem.read8 = m)
    (rgs : Loop a i s55) : Runs e m a s55 (loopLog e m a i n) := by
  induction n generalizing i s55 with
  | zero =>
    have last : i = a.count := by omega
    subst i
    have hc := he.num
    let flags55 := (AddWithCarry64 (addr (a.count)) (~~~(addr (a.count))) true).2
    let s56 := (s55.setPState flags55).advancePC
    have step55 : Fragment e s55 (s56) (quiet e 55) :=
      single ha.1 H55.mem.loaded H55.running H55.pc (by unfold lengthOf;decide)
        (regOp .SUBS .xzr (r 9) (r 5)) rfl rfl rfl (by
          rw [cmpStep,show get s55 9 = addr (a.count) from rgs.x9,show get s55 5 = addr (a.count) from rgs.x5] <;> rfl) (Event.mk.injEq .. |>.mpr ⟨H55.pc,H55.sp,rfl,rfl⟩)
    have H56 := H55.flags flags55
    have step56 : Fragment e s56 (if (a.count) < (a.count) then s56.advancePC else s56.setPC (s56.pc+360)) (quiet e 56) :=
      single ha.1 H56.mem.loaded H56.running H56.pc (by unfold lengthOf;decide)
        (.bCond .CS 360) rfl rfl rfl (by
          change (if ConditionHolds .CS flags55 then s56.setPC (s56.pc+360) else s56.advancePC) = _
          unfold flags55
          simp only [ConditionHolds,subC,← Nat.not_lt,ite_not,decide_eq_true_eq,
            BitVec.toNat_ofNat,Nat.mod_eq_of_lt (show (a.count) < 2^64 from by omega),
            Nat.mod_eq_of_lt (show (a.count) < 2^64 from by omega)]) (Event.mk.injEq .. |>.mpr ⟨H56.pc,H56.sp,rfl,rfl⟩)
    rw [ite_eq_right (Nat.lt_irrefl _)] at step56
    have rest := reject he ha _ (H56.jump (j := 146) 360 (by decide)) mem rgs.x2 (absent he prior)
    obtain ⟨f,walk,post⟩ := rest
    exact ⟨f,step55 _ _ (step56 _ _ (walk)),post⟩
  | succ n ih =>
    have hi : i < a.count := by omega
    have hb := he.bounds
    have hc := he.range hi
    have num := he.num
    let flags55 := (AddWithCarry64 (addr (i)) (~~~(addr (a.count))) true).2
    let s56 := (s55.setPState flags55).advancePC
    have step55 : Fragment e s55 (s56) (quiet e 55) :=
      single ha.1 H55.mem.loaded H55.running H55.pc (by unfold lengthOf;decide)
        (regOp .SUBS .xzr (r 9) (r 5)) rfl rfl rfl (by
          rw [cmpStep,show get s55 9 = addr (i) from rgs.x9,show get s55 5 = addr (a.count) from rgs.x5] <;> rfl) (Event.mk.injEq .. |>.mpr ⟨H55.pc,H55.sp,rfl,rfl⟩)
    have H56 := H55.flags flags55
    have step56 : Fragment e s56 (if (i) < (a.count) then s56.advancePC else s56.setPC (s56.pc+360)) (quiet e 56) :=
      single ha.1 H56.mem.loaded H56.running H56.pc (by unfold lengthOf;decide)
        (.bCond .CS 360) rfl rfl rfl (by
          change (if ConditionHolds .CS flags55 then s56.setPC (s56.pc+360) else s56.advancePC) = _
          unfold flags55
          simp only [ConditionHolds,subC,← Nat.not_lt,ite_not,decide_eq_true_eq,
            BitVec.toNat_ofNat,Nat.mod_eq_of_lt (show (i) < 2^64 from by omega),
            Nat.mod_eq_of_lt (show (a.count) < 2^64 from by omega)]) (Event.mk.injEq .. |>.mpr ⟨H56.pc,H56.sp,rfl,rfl⟩)
    rw [ite_eq_left hi] at step56
    have rest : Runs e m a s56.advancePC
        (compareLog e m (checkLog e m a i) (advanceLog e (loopLog e m a (i+1) n))
          12 57 (a.request+20) (cursor a i)) := by
      refine compareWords ha (Or.inr rfl) _ _ _ _ _ _ _ _ _ (hitBlocks (shape a))
        H56.follow mem ?_ ?_ (fun j hj => (by right;rw [← BitVec.ofNat_add];unfold Within;rw [BitVec.toNat_ofNat,Nat.mod_eq_of_lt (by omega)];omega)) (fun j hj => (by left;rw [← BitVec.ofNat_add];unfold Within;rw [BitVec.toNat_ofNat,Nat.mod_eq_of_lt (by omega)];omega)) ?_ ?_
      · have z : get s56.advancePC 1 = addr a.request := rgs.x1
        rw [z,← BitVec.ofNat_add] <;> rfl
      · have z : get s56.advancePC 4 = addr (cursor a i) := rgs.x4
        rw [z,← BitVec.ofNat_add] <;> rfl
      · intro t ht stay yes
        exact check he ha hi t ht (by rw [stay.mem];exact mem)
          ((stay.reg 0 (by decide) (by decide)).trans rgs.x0) ((stay.reg 1 (by decide) (by decide)).trans rgs.x1) ((stay.reg 2 (by decide) (by decide)).trans rgs.x2) ((stay.reg 4 (by decide) (by decide)).trans rgs.x4)
          (found he hi prior yes)
      · intro t ht stay no
        exact advance ha t ht (by rw [stay.mem];exact mem)
          ⟨((stay.reg 0 (by decide) (by decide)).trans rgs.x0),((stay.reg 1 (by decide) (by decide)).trans rgs.x1),((stay.reg 2 (by decide) (by decide)).trans rgs.x2),((stay.reg 4 (by decide) (by decide)).trans rgs.x4),((stay.reg 5 (by decide) (by decide)).trans rgs.x5),((stay.reg 9 (by decide) (by decide)).trans rgs.x9)⟩ _
          (ih (i+1) (by omega) (priorNext prior no))
    obtain ⟨f,walk,post⟩ := rest
    exact ⟨f,step55 _ _ (step56 _ _ (walk)),post⟩

private theorem start {e : Env} {a : Args} {m : Lantern.Reference.Memory}
    (he : Entry m a) (ha : admitted e m a) (s48 : State) (H48 : Ready e a 48 s48)
    (mem : s48.mem.read8 = m) (x0 : get s48 0 = addr a.state)
    (x1 : get s48 1 = addr a.request) (x2 : get s48 2 = addr a.out) (yes : gate m a) :
    Runs e m a s48 (startLog e m a) := by
  have hb := he.bounds
  have mono : cursor a 0 ≤ cursor a a.count := by unfold cursor;omega
  let s49 := (put s48 3 (addr (valRef (shape a)%65536))).advancePC
  obtain ⟨step48,H49⟩ := logicalStep ha (s := s48) H48 3 (addr (valRef (shape a)%65536))
    (by decide) (by unfold lengthOf;decide) (movZ 3 (BitVec.ofNat 16 (valRef (shape a)))) rfl (by
      have v : ∀ p, e.prog.evalInst (instruction p 48) s48 =
          (put s48 3 (addr (valRef p%65536))).advancePC := by intro p;cases p <;> rfl
      exact v (shape a))
    (Event.mk.injEq .. |>.mpr ⟨H48.pc,H48.sp,rfl,rfl⟩) rfl rfl
  let s50 := (put s49 3 (addr (valRef (shape a)))).advancePC
  obtain ⟨step49,H50⟩ := logicalStep ha (s := s49) H49 3 (addr (valRef (shape a)))
    (by decide) (by unfold lengthOf;decide) (.moveWide .W64 .MOVK (r 3) (BitVec.ofNat 16 (valRef (shape a) / 65536)) 16) rfl (by
      have v : ∀ p, e.prog.evalInst (.moveWide .W64 .MOVK (r 3) (BitVec.ofNat 16 (valRef p / 65536)) 16) s49 =
          (put s49 3 ((get s49 3 &&& ~~~(65535#64 <<< 16)) |||
            ((BitVec.ofNat 16 (valRef p / 65536)).zeroExtend 64 <<< 16))).advancePC := by
        intro p
        simp only [Program.evalInst,execInstWithSvc,execMoveWide,State.readReg,State.writeReg]
      rw [v,show get s49 3 = addr (valRef (shape a)%65536) from rfl]
      cases shape a <;> rfl)
    (Event.mk.injEq .. |>.mpr ⟨H49.pc,H49.sp,rfl,rfl⟩) rfl rfl
  let s51 := (put s50 3 (addr (headAt a))).advancePC
  obtain ⟨step50,H51⟩ := logicalStep ha (s := s50) H50 3 (addr (headAt a))
    (by decide) (by unfold lengthOf;decide) (regOp .ADD (r 3) (r 0) (r 3)) rfl (by
      rw [addRegStep,show get s50 0 = addr a.state from x0,
        show get s50 3 = addr (valRef (shape a)) from rfl,← BitVec.ofNat_add]
      rfl)
    (Event.mk.injEq .. |>.mpr ⟨H50.pc,H50.sp,rfl,rfl⟩) rfl rfl
  have x3 : get s51 3 = addr (headAt a) := rfl
  obtain ⟨step51,H52⟩ := readStep ha (s := s51) H51 4 3 0 (headAt a)
    (by decide) (by unfold lengthOf;decide) rfl (by have src : get s51 3 = addr (headAt a) := x3;rw [src,← BitVec.ofNat_add] <;> rfl) (fun j hj => (by left;rw [← BitVec.ofNat_add];unfold Within;rw [BitVec.toNat_ofNat,Nat.mod_eq_of_lt (by omega)];omega))
  have val51 : u64At s51.mem.read8 (headAt a) = a.offset := by
    change u64At s48.mem.read8 _ = _;rw [mem,he.offsetEq]
  rw [val51] at step51 H52
  let s52 := (put s51 4 (addr (a.offset))).advancePC
  let s53 := (put s52 4 (addr (cursor a 0))).advancePC
  obtain ⟨step52,H53⟩ := logicalStep ha (s := s52) H52 4 (addr (cursor a 0))
    (by decide) (by unfold lengthOf;decide) (regOp .ADD (r 4) (r 0) (r 4)) rfl (by
      rw [addRegStep,show get s52 0 = addr a.state from x0,
        show get s52 4 = addr (a.offset) from rfl,← BitVec.ofNat_add]
      rfl)
    (Event.mk.injEq .. |>.mpr ⟨H52.pc,H52.sp,rfl,rfl⟩) rfl rfl
  obtain ⟨step53,H54⟩ := readStep ha (s := s53) H53 5 3 8 (headAt a+8)
    (by decide) (by unfold lengthOf;decide) rfl (by have src : get s53 3 = addr (headAt a) := x3;rw [src,← BitVec.ofNat_add] <;> rfl) (fun j hj => (by left;rw [← BitVec.ofNat_add];unfold Within;rw [BitVec.toNat_ofNat,Nat.mod_eq_of_lt (by omega)];omega))
  have val53 : u64At s53.mem.read8 (headAt a+8) = a.count := by
    change u64At s48.mem.read8 _ = _;rw [mem,he.countEq]
  rw [val53] at step53 H54
  let s54 := (put s53 5 (addr (a.count))).advancePC
  let s55 := (put s54 9 (0)).advancePC
  obtain ⟨step54,H55⟩ := logicalStep ha (s := s54) H54 9 (0)
    (by decide) (by unfold lengthOf;decide) (movZ 9 0) rfl (movZStep e.prog s54 9 0)
    (Event.mk.injEq .. |>.mpr ⟨H54.pc,H54.sp,rfl,rfl⟩) rfl rfl
  have rest := scan he ha a.count 0 (by omega) ⟨yes,fun j hj => by omega⟩ s55 H55 mem
    ⟨x0,x1,x2,rfl,rfl,rfl⟩
  obtain ⟨f,walk,post⟩ := rest
  exact ⟨f,step48 _ _ (step49 _ _ (step50 _ _ (step51 _ _ (step52 _ _ (step53 _ _ (step54 _ _ (walk))))))),post⟩
theorem execution (e : Env) (m : Lantern.Reference.Memory) (a : Args)
    (he : Entry m a) (ha : admitted e m a) :
    Runs e m a e.state (footprint e m a) := by
  let s0 := e.state
  have H0 : Ready e a 0 s0 :=
    ⟨by simpa [s0,pcAt,ha.1.offset] using ha.2.pc,ha.2.running,
      ⟨ha.2.loaded,fun _ => rfl,fun _ h => h⟩,rfl,rfl,fun _ _ _ => rfl⟩
  have mem : s0.mem.read8 = m := funext ha.2.memory
  have x0 : get s0 0 = addr a.state := ha.2.argRegs 0 (by simp [argsList])
  have x1 : get s0 1 = addr a.request := ha.2.argRegs 1 (by simp [argsList])
  have hb := he.bounds
  have x2 : get s0 2 = addr a.out := ha.2.argRegs 2 (by simp [argsList])

  refine compareWords ha (Or.inl rfl) _ _ _ _ _ _ _ _ _ (gateBlocks (shape a))
    H0 mem (by rw [x1,← BitVec.ofNat_add]) (by rw [x1,← BitVec.ofNat_add])
    (fun j hj => (by right;rw [← BitVec.ofNat_add];unfold Within;rw [BitVec.toNat_ofNat,Nat.mod_eq_of_lt (by omega)];omega)) (fun j hj => (by right;rw [← BitVec.ofNat_add];unfold Within;rw [BitVec.toNat_ofNat,Nat.mod_eq_of_lt (by omega)];omega)) ?_ ?_
  · intro t ht stay yes
    exact start he ha t ht (by rw [stay.mem];exact mem)
      ((stay.reg 0 (by decide) (by decide)).trans x0) ((stay.reg 1 (by decide) (by decide)).trans x1) ((stay.reg 2 (by decide) (by decide)).trans x2) yes
  · intro t ht stay no
    exact reject he ha t ht (by rw [stay.mem];exact mem) ((stay.reg 2 (by decide) (by decide)).trans x2) (different no)

private theorem compareSafe {e : Env} {a : Args} {m : Lantern.Reference.Memory}
    {yes no : List Event} {fuel : Nat} (n k x y : Nat)
    (px : ∀ j < 4*n, Readable a (addr x+addr j)) (py : ∀ j < 4*n, Readable a (addr y+addr j))
    (hy : Safe e a yes fuel) (hn : Safe e a no fuel) :
    Safe e a (compareLog e m yes no n k x y) (fuel+4*n) := by
  induction n generalizing k x y with
  | zero => exact hy
  | succ n ih =>
    have cont := ih (k+4) (x+4) (y+4)
      (fun j hj => by unfold addr;rw [BitVec.ofNat_add,BitVec.add_assoc,← BitVec.ofNat_add];exact px _ (by omega))
      (fun j hj => by unfold addr;rw [BitVec.ofNat_add,BitVec.add_assoc,← BitVec.ofNat_add];exact py _ (by omega))
    have tail : Safe e a (if u32At m x = u32At m y then
        compareLog e m yes no n (k+4) (x+4) (y+4) else no) (fuel+4*n) := by
      split
      · exact cont
      · exact hn.raise (by omega)
    rw [compareLog]
    exact (((((tail.skip (k+3)).skip (k+2)).io (k+1) false y 4
      (fun j hj => py j (by omega))).io k false x 4 (fun j hj => px j (by omega))).raise (by omega))

theorem safety (e : Env) (m : Lantern.Reference.Memory) (a : Args) (he : Entry m a) :
    Safe e a (footprint e m a) (stepBound m a) := by
  have nil : Safe e a [] 0 := ⟨by simp,rfl,by simp,by simp⟩
  have hb := he.bounds
  have mono : cursor a 0 ≤ cursor a a.count := by unfold cursor;omega
  have stop : Safe e a (noLog e a) 4 := ((((nil.skip 149).skip 148).io 147 true (a.out) 8 (fun j hj => (by rw [← BitVec.ofNat_add];exact addrIn he.outFit hj))).skip 146)
  have accept : Safe e a (yesLog e a) 4 := ((((nil.skip 142).skip 141).io 140 true (a.out) 8 (fun j hj => (by rw [← BitVec.ofNat_add];exact addrIn he.outFit hj))).skip 139)
  have check (i : Nat) (hi : i < a.count) : Safe e a (checkLog e m a i) 38 := by
    have hc := he.range hi
    have ex : Safe e a (exitLog e m a i) 8 := by
      unfold exitLog
      split
      · exact ((((accept.skip 138).skip 137).skip 136).io 135 false (cursor a i+112) 8 (fun j hj => (by left;rw [← BitVec.ofNat_add];unfold Within;rw [BitVec.toNat_ofNat,Nat.mod_eq_of_lt (by omega)];omega)))
      · exact ((((stop.skip 138).skip 137).skip 136).io 135 false (cursor a i+112) 8 (fun j hj => (by left;rw [← BitVec.ofNat_add];unfold Within;rw [BitVec.toNat_ofNat,Nat.mod_eq_of_lt (by omega)];omega)))
    have act : Safe e a (activeLog e m a i) 13 := by
      unfold activeLog
      split
      · exact (((((stop.skip 134).skip 133).io 132 false (cursor a i+104) 8 (fun j hj => (by left;rw [← BitVec.ofNat_add];unfold Within;rw [BitVec.toNat_ofNat,Nat.mod_eq_of_lt (by omega)];omega))).skip 131).io 130 false (a.state+48) 8 (fun j hj => (by left;rw [← BitVec.ofNat_add];unfold Within;rw [BitVec.toNat_ofNat,Nat.mod_eq_of_lt (by omega)];omega))).raise (by decide)
      · exact (((((ex.skip 134).skip 133).io 132 false (cursor a i+104) 8 (fun j hj => (by left;rw [← BitVec.ofNat_add];unfold Within;rw [BitVec.toNat_ofNat,Nat.mod_eq_of_lt (by omega)];omega))).skip 131).io 130 false (a.state+48) 8 (fun j hj => (by left;rw [← BitVec.ofNat_add];unfold Within;rw [BitVec.toNat_ofNat,Nat.mod_eq_of_lt (by omega)];omega)))
    have ad : Safe e a (compareLog e m (activeLog e m a i) (noLog e a) 5 110 a.request (cursor a i+60)) 33 :=
      compareSafe 5 110 _ _ (fun j hj => (by right;rw [← BitVec.ofNat_add];unfold Within;rw [BitVec.toNat_ofNat,Nat.mod_eq_of_lt (by omega)];omega)) (fun j hj => (by left;rw [← BitVec.ofNat_add];unfold Within;rw [BitVec.toNat_ofNat,Nat.mod_eq_of_lt (by omega)];omega)) act (stop.raise (by decide))
    unfold checkLog
    split
    · exact (((((ad.skip 109).skip 108).skip 107).skip 106).io 105 false (cursor a i+48) 8 (fun j hj => (by left;rw [← BitVec.ofNat_add];unfold Within;rw [BitVec.toNat_ofNat,Nat.mod_eq_of_lt (by omega)];omega)))
    · exact (((((stop.skip 109).skip 108).skip 107).skip 106).io 105 false (cursor a i+48) 8 (fun j hj => (by left;rw [← BitVec.ofNat_add];unfold Within;rw [BitVec.toNat_ofNat,Nat.mod_eq_of_lt (by omega)];omega))).raise (by decide)
  have iter (n i : Nat) (ct : i+n = a.count) : Safe e a (loopLog e m a i n) (45+53*n) := by
    induction n generalizing i with
    | zero => exact ((stop.skip 56).skip 55).raise (by decide)
    | succ n ih =>
      have hi : i < a.count := by omega
      have hc := he.range hi
      have tail := ih (i+1) (by omega)
      have adv : Safe e a (advanceLog e (loopLog e m a (i+1) n)) (45+53*n+3) :=
        (((tail.skip 145).skip 144).skip 143)
      have cmp := compareSafe (m := m) 12 57 (a.request+20) (cursor a i)
        (fun j hj => (by right;rw [← BitVec.ofNat_add];unfold Within;rw [BitVec.toNat_ofNat,Nat.mod_eq_of_lt (by omega)];omega)) (fun j hj => (by left;rw [← BitVec.ofNat_add];unfold Within;rw [BitVec.toNat_ofNat,Nat.mod_eq_of_lt (by omega)];omega))
        ((check i hi).raise (v := 45+53*n+3) (by omega)) adv
      exact ((cmp.skip 56).skip 55).raise (by omega)
  have tail := iter a.count 0 (by omega)
  have start : Safe e a (startLog e m a) (45+53*a.count+7) :=
    (((((((tail.skip 54).io 53 false (headAt a+8) 8 (fun j hj => (by left;rw [← BitVec.ofNat_add];unfold Within;rw [BitVec.toNat_ofNat,Nat.mod_eq_of_lt (by omega)];omega))).skip 52).io 51 false (headAt a) 8 (fun j hj => (by left;rw [← BitVec.ofNat_add];unfold Within;rw [BitVec.toNat_ofNat,Nat.mod_eq_of_lt (by omega)];omega))).skip 50).skip 49).skip 48)
  exact (compareSafe (m := m) 12 0 (a.request+20) (a.request+68)
    (fun j hj => (by right;rw [← BitVec.ofNat_add];unfold Within;rw [BitVec.toNat_ofNat,Nat.mod_eq_of_lt (by omega)];omega)) (fun j hj => (by right;rw [← BitVec.ofNat_add];unfold Within;rw [BitVec.toNat_ofNat,Nat.mod_eq_of_lt (by omega)];omega))
    start (stop.raise (by omega))).raise (by unfold stepBound;omega)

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
    fun _ _ h => False.elim h, fun _ => rfl, ?_, ?_, hs.steps, rfl⟩, retOk.1⟩
  · intro c hc
    change c ∈ calls e trace at hc
    rw [hs.silent] at hc
    exact (List.not_mem_nil hc).elim
  · exact Nat.le_of_eq (stackUse_eq_zero_of_sp e _ hs.sp)



private theorem compareSame {e₁ e₂ : Env} {m₁ m₂ : Lantern.Reference.Memory} {a : Args}
    (hp : SamePublic e₁ e₂)
    (hm : ∀ p, contract.readable m₁ a p → ¬contract.secret m₁ a p → m₁ p = m₂ p)
    (n k x y : Nat) (px : ∀ j < 4*n, Readable a (addr x+addr j))
    (py : ∀ j < 4*n, Readable a (addr y+addr j))
    {yes no yes' no' : List Event} (hy : yes = yes') (hn : no = no') :
    compareLog e₁ m₁ yes no n k x y = compareLog e₂ m₂ yes' no' n k x y := by
  induction n generalizing k x y with
  | zero => exact hy
  | succ n ih =>
    have cont := ih (k+4) (x+4) (y+4)
      (fun j hj => by unfold addr;rw [BitVec.ofNat_add,BitVec.add_assoc,← BitVec.ofNat_add];exact px _ (by omega))
      (fun j hj => by unfold addr;rw [BitVec.ofNat_add,BitVec.add_assoc,← BitVec.ofNat_add];exact py _ (by omega))
    have eq (p : Nat) (per : ∀ j < 4*(n+1), Readable a (addr p+addr j)) :
        u32At m₁ p = u32At m₂ p := by
      apply readCongr
      intro j hj
      exact hm _ (by have h := per j (by omega);rw [← BitVec.ofNat_add] at h;exact h) (fun h => h)
    rw [compareLog,compareLog,cont,eq x px,eq y py,hn]
    simp only [quiet,shortLog,pcAt,hp.1,hp.2.2.2.2.2.1]


private theorem sameLog {e₁ e₂ : Env} {m₁ m₂ : Lantern.Reference.Memory} {a : Args}
    (he : Entry m₁ a) (hp : SamePublic e₁ e₂)
    (hm : ∀ p, contract.readable m₁ a p → ¬contract.secret m₁ a p → m₁ p = m₂ p) :
    footprint e₁ m₁ a = footprint e₂ m₂ a := by


  have hb := he.bounds
  have no : noLog e₁ a = noLog e₂ a := by simp only [noLog,quiet,readLog,writeLog,pcAt,hp.1,hp.2.2.2.2.2.1]
  have check (i : Nat) (hi : i < a.count) : checkLog e₁ m₁ a i = checkLog e₂ m₂ a i := by
    have hc := he.range hi
    have eq (p w : Nat) (bound : a.state ≤ p ∧ p+w ≤ a.state+a.extent) :
        readLE m₁ p w = readLE m₂ p w := by
      apply readCongr
      intro j hj
      exact hm _ (Or.inl (by unfold Within;rw [BitVec.toNat_ofNat,Nat.mod_eq_of_lt (by omega)];omega)) (fun h => h)
    have pre : u8At m₁ (cursor a i+48) = u8At m₂ (cursor a i+48) := by
      rw [← low,← low,u64At,u64At,eq _ _ (by omega)]
    have act : activeLog e₁ m₁ a i = activeLog e₂ m₂ a i := by
      simp only [activeLog,exitLog,yesLog,noLog,u64At,eq (cursor a i+104) 8 (by omega),
        eq (cursor a i+112) 8 (by omega),quiet,readLog,writeLog,pcAt,hp.1,hp.2.2.2.2.2.1] <;> rfl
    have cmp := compareSame hp hm 5 110 a.request (cursor a i+60)
      (fun j hj => (by right;rw [← BitVec.ofNat_add];unfold Within;rw [BitVec.toNat_ofNat,Nat.mod_eq_of_lt (by omega)];omega)) (fun j hj => (by left;rw [← BitVec.ofNat_add];unfold Within;rw [BitVec.toNat_ofNat,Nat.mod_eq_of_lt (by omega)];omega)) act no
    rw [checkLog,checkLog,cmp,pre,no]
    simp only [quiet,readLog,writeLog,pcAt,hp.1,hp.2.2.2.2.2.1]
  have loop (n i : Nat) (ct : i+n = a.count) : loopLog e₁ m₁ a i n = loopLog e₂ m₂ a i n := by
    induction n generalizing i with
    | zero => simp only [loopLog,no,quiet,readLog,writeLog,pcAt,hp.1,hp.2.2.2.2.2.1]
    | succ n ih =>
      have hi : i < a.count := by omega
      have hc := he.range hi
      have adv : advanceLog e₁ (loopLog e₁ m₁ a (i+1) n) = advanceLog e₂ (loopLog e₂ m₂ a (i+1) n) := by
        rw [advanceLog,advanceLog,ih (i+1) (by omega)]
        simp only [quiet,readLog,writeLog,pcAt,hp.1,hp.2.2.2.2.2.1]
      have cmp := compareSame hp hm 12 57 (a.request+20) (cursor a i)
        (fun j hj => (by right;rw [← BitVec.ofNat_add];unfold Within;rw [BitVec.toNat_ofNat,Nat.mod_eq_of_lt (by omega)];omega)) (fun j hj => (by left;rw [← BitVec.ofNat_add];unfold Within;rw [BitVec.toNat_ofNat,Nat.mod_eq_of_lt (by omega)];omega)) (check i hi) adv
      rw [loopLog,loopLog,cmp]
      simp only [quiet,readLog,writeLog,pcAt,hp.1,hp.2.2.2.2.2.1]
  have start : startLog e₁ m₁ a = startLog e₂ m₂ a := by
    rw [startLog,startLog,loop _ _ (by omega)]
    simp only [quiet,readLog,writeLog,pcAt,hp.1,hp.2.2.2.2.2.1]
  exact compareSame hp hm 12 0 (a.request+20) (a.request+68)
    (fun j hj => (by right;rw [← BitVec.ofNat_add];unfold Within;rw [BitVec.toNat_ofNat,Nat.mod_eq_of_lt (by omega)];omega)) (fun j hj => (by right;rw [← BitVec.ofNat_add];unfold Within;rw [BitVec.toNat_ofNat,Nat.mod_eq_of_lt (by omega)];omega)) start no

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

abbrev ControlTrace := Lantern.Reference.IsValidSwitchToCompoundingRequest.ControlTrace machine controlExecution

theorem controlTrace : ControlTrace := by
  intro e₁ e₂ m₁ m₂ a f₁ f₂ pcs₁ pcs₂ he₁ he₂ ha₁ ha₂ hp hm ex₁ ex₂
  obtain ⟨_, hw₁, _⟩ := execution e₁ m₁ a he₁ ha₁
  obtain ⟨_, hw₂, _⟩ := execution e₂ m₂ a he₂ ha₂
  obtain ⟨t₁, hx₁, rfl⟩ := ex₁
  obtain ⟨t₂, hx₂, rfl⟩ := ex₂
  rw [(DWalk.unique hx₁ hw₁).2, (DWalk.unique hx₂ hw₂).2]
  exact congrArg (List.map Event.pc) (sameLog he₁ hp hm)


private def sampleArgs : Args := ⟨.minimal,.electra,0x2000000,0x2020000,0x2010000,0x8000,0x8000,0,#[]⟩
private def sampleBase : Lantern.Reference.Address := 0x37b040
private def sampleProg : Program := .ofWords sampleBase (words .minimal).toList
private def sampleData (p : Lantern.Reference.Address) : BitVec 8 :=
  if p = 0x2000001 then 128 else
  if p = 0x2001129 then 128 else
  0
private def sampleMem : Arm64.Memory := {
  cells := fun p => if sampleBase.toNat ≤ p.toNat ∧ p.toNat < sampleBase.toNat + 600 then
    some (some Perm.rx, (sampleProg).code[(p - sampleBase).toNat]!)
    else some (some Perm.rw, sampleData p)
}
private def sampleEnv : Env := {
  state := {
    pc := sampleBase
    sp := 0x3000000
    regs := ((RegFile.empty.write 0 (addr sampleArgs.state)).write 1 (addr sampleArgs.request)).write 2 (addr sampleArgs.out)
    mem := (sampleMem)
    status := .Running
  }
  prog := (sampleProg)
  base := sampleBase
  textBytes := 600
  calleeName := fun _ => ""
  mkEvent := event
  stackBytes := 0
  entryOffset := 0
}

private theorem sampleLoaded : (sampleProg).CodeLoaded (sampleMem) := by
  unfold Program.CodeLoaded
  refine ⟨by decide, by decide, ?_⟩
  intro i hi
  change i < 600 at hi
  have hp : (sampleBase + addr i).toNat = 0x37b040 + i := by
    rw [BitVec.toNat_add, BitVec.toNat_ofNat, show sampleBase.toNat = 0x37b040 from rfl,
      Nat.mod_eq_of_lt (by omega : i < 2 ^ 64), Nat.mod_eq_of_lt (by omega)]
  have hi' : (sampleBase + addr i - sampleBase).toNat = i := by
    rw [show sampleBase + addr i - sampleBase = addr i by bv_omega]
    rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]
  have hc : (sampleMem).cells (sampleBase + addr i) = some (some Perm.rx, (sampleProg).code[i]) := by
    simp only [sampleMem, hp, show sampleBase.toNat = 0x37b040 from rfl, hi']
    rw [ite_eq_left (by omega : 0x37b040 ≤ 0x37b040 + i ∧ 0x37b040 + i < 0x37b040 + 600),
      getElem!_pos (sampleProg).code i hi]
  change (sampleMem).read8 (sampleBase + addr i) = _ ∧ (sampleMem).perm (sampleBase + addr i) = some Perm.rx ∧
    (sampleMem).isLazyFree (sampleBase + addr i) = false
  simp [Arm64.Memory.read8, Arm64.Memory.perm, Arm64.Memory.isLazyFree, hc] <;> exact ⟨rfl, rfl⟩

private theorem samplePerm (q : Lantern.Reference.Address) (hq : 0x37b040 + 600 ≤ q.toNat) :
    (sampleMem).canRead q 1 = true ∧ (sampleMem).canWrite q 1 = true := by
  have hc : (sampleMem).cells q = some (some Perm.rw, sampleData q) := by
    change (if 0x37b040 ≤ q.toNat ∧ q.toNat < 0x37b040 + 600 then _ else _) = _
    rw [ite_eq_right (by omega : ¬(0x37b040 ≤ q.toNat ∧ q.toNat < 0x37b040 + 600))]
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
      have hw : Within 0x2010000 8 q := hq
      unfold Within at hw
      change 0x37b040 ≤ q.toNat ∧ q.toNat < 0x37b040 + 600 at h
      omega
    · intro q hq
      change 0x3000000 - 0 ≤ q.toNat ∧ q.toNat < 0x3000000 at hq
      omega
    · intro q hq
      change Within 0x2000000 0x8000 q ∨ Within 0x2020000 116 q at hq
      unfold Within at hq
      exact ((samplePerm) q (by omega)).1
    · intro q hq
      change Writable sampleArgs q at hq
      have hw : Within 0x2010000 8 q := hq
      unfold Within at hw
      exact (samplePerm) q (by omega)

end Lantern.Proofs.ARM64.lantern_is_valid_switch_to_compounding_request

namespace Lantern.ARM64.lantern_is_valid_switch_to_compounding_request

abbrev machine := Lantern.Proofs.ARM64.lantern_is_valid_switch_to_compounding_request.machine
abbrev stepBound := Lantern.Proofs.ARM64.lantern_is_valid_switch_to_compounding_request.stepBound

theorem equal : Lantern.Reference.IsValidSwitchToCompoundingRequest.spec.Equal .arm64 stepBound machine :=
  Lantern.Proofs.ARM64.lantern_is_valid_switch_to_compounding_request.equal

theorem publicTrace : Lantern.Reference.IsValidSwitchToCompoundingRequest.spec.PublicTrace machine :=
  Lantern.Proofs.ARM64.lantern_is_valid_switch_to_compounding_request.publicTrace

theorem nonVacuity : ∃ e m a, Lantern.Reference.IsValidSwitchToCompoundingRequest.spec.entry m a ∧ machine.admissible e m a :=
  Lantern.Proofs.ARM64.lantern_is_valid_switch_to_compounding_request.nonVacuity

theorem controlTrace : Lantern.Proofs.ARM64.lantern_is_valid_switch_to_compounding_request.ControlTrace :=
  Lantern.Proofs.ARM64.lantern_is_valid_switch_to_compounding_request.controlTrace

end Lantern.ARM64.lantern_is_valid_switch_to_compounding_request
