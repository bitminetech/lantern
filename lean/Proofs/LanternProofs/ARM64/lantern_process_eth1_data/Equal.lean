import LanternProofs.ARM64.lantern_seen_size.TailOps
import LanternProofs.ARM64.lantern_store_size.Execution
import LanternReference.GetMaxPayloadGasLimit
import LanternProofs.ProcessEth1Data
import LanternModels.ARM64.lantern_process_eth1_dataImage
import LanternProofs.ARM64.lantern_app_store_slot.Loop

namespace Lantern.Proofs.ARM64.lantern_process_eth1_data

open Arm64 Lantern.Contract Lantern.Models Lantern.Models.ARM64
open Lantern.Reference Lantern.Reference.ProcessEth1Data
open Lantern.Proofs.ARM64.Contract Lantern.Proofs.ARM64.Helpers Lantern.Proofs.ARM64.Helpers.Mem
open Lantern.Proofs.ARM64.lantern_app_store_slot
  (r get put load movZ regOp retInst event loadStep movZStep immOp subResult cmpStep subC subZ addRegStep subRegStep retStep
    getPutSame getPutOther getNext getPc pcAt advancePcAt pcForward)

set_option linter.unusedSimpArgs false
set_option maxHeartbeats 1250000
set_option maxRecDepth 6144

private abbrev contract := spec

abbrev stepBound (_ : Lantern.Reference.Memory) (a : Args) := 110+40*a.count

def words (p : Preset) := match p with
  | .mainnet => lantern_process_eth1_data.words0
  | .minimal => lantern_process_eth1_data.words1

def lengthOf (_ : Preset) := 104

private abbrev field (dst base : Nat) (off : BitVec 64) : Instr :=
  .ldr .W64 .X64 false (r dst) (.Offset (r base) off)

private abbrev publish (src : Reg) (base : Nat) (off : BitVec 64) : Instr :=
  .str .X64 src (.Offset (r base) off)
private abbrev high (dst n : Nat) : Instr :=
  .addSubImm .W64 .ADD (r dst) (r 0) (BitVec.ofNat 12 (n/4096)) true

def instruction (p : Preset) : Nat → Instr
  | 0 => field 6 3 0
  | 1 => .addSubImm .W64 .SUBS .xzr (r 6) 256 true
  | 2 => .bCond .CC 52
  | 3 => high 13 (ProcessEth1Data.field p)
  | 4 => field 5 13 272
  | 5 => field 9 13 280
  | 6 => field 6 13 296
  | 7 => .addSubImm .W64 .SUBS .xzr (r 9) (BitVec.ofNat 12 (period p)) false
  | 8 => .bCond .CS 28
  | 9 => regOp .SUB (r 6) (r 6) (r 5)
  | 10 => movZ 7 72
  | 11 => .dataProc3 .W64 .MADD (r 8) (r 9) (r 7) .xzr
  | 12 => regOp .SUB (r 6) (r 6) (r 8)
  | 13 => regOp .SUBS .xzr (r 6) (r 7)
  | 14 => .bCond .CS 12
  | 15 => movZ 0 1
  | 16 => retInst
  | 17 => regOp .ADD (r 5) (r 0) (r 5)
  | 18 => movZ 10 1
  | 19 => .logicalShift .W64 .ORR (r 11) .xzr (r 9) .LSL 0
  | 20 => .cbz .W64 false (r 11) 164
  | 21 => field 6 5 0
  | 22 => field 7 1 104
  | 23 => regOp .SUBS .xzr (r 6) (r 7)
  | 24 => .bCond .NE 136
  | 25 => field 6 5 8
  | 26 => field 7 1 112
  | 27 => regOp .SUBS .xzr (r 6) (r 7)
  | 28 => .bCond .NE 120
  | 29 => field 6 5 16
  | 30 => field 7 1 120
  | 31 => regOp .SUBS .xzr (r 6) (r 7)
  | 32 => .bCond .NE 104
  | 33 => field 6 5 24
  | 34 => field 7 1 128
  | 35 => regOp .SUBS .xzr (r 6) (r 7)
  | 36 => .bCond .NE 88
  | 37 => field 6 5 32
  | 38 => field 7 1 136
  | 39 => regOp .SUBS .xzr (r 6) (r 7)
  | 40 => .bCond .NE 72
  | 41 => field 6 5 40
  | 42 => field 7 1 144
  | 43 => regOp .SUBS .xzr (r 6) (r 7)
  | 44 => .bCond .NE 56
  | 45 => field 6 5 48
  | 46 => field 7 1 152
  | 47 => regOp .SUBS .xzr (r 6) (r 7)
  | 48 => .bCond .NE 40
  | 49 => field 6 5 56
  | 50 => field 7 1 160
  | 51 => regOp .SUBS .xzr (r 6) (r 7)
  | 52 => .bCond .NE 24
  | 53 => field 6 5 64
  | 54 => field 7 1 168
  | 55 => regOp .SUBS .xzr (r 6) (r 7)
  | 56 => .bCond .NE 8
  | 57 => immOp .ADD 10 10 1
  | 58 => immOp .ADD 5 5 72
  | 59 => immOp .SUB 11 11 1
  | 60 => .cbz .W64 true (r 11) (-156)
  | 61 => immOp .ADD 9 9 1
  | 62 => publish (r 9) 13 280
  | 63 => field 6 1 104
  | 64 => publish (r 6) 5 0
  | 65 => field 6 1 112
  | 66 => publish (r 6) 5 8
  | 67 => field 6 1 120
  | 68 => publish (r 6) 5 16
  | 69 => field 6 1 128
  | 70 => publish (r 6) 5 24
  | 71 => field 6 1 136
  | 72 => publish (r 6) 5 32
  | 73 => field 6 1 144
  | 74 => publish (r 6) 5 40
  | 75 => field 6 1 152
  | 76 => publish (r 6) 5 48
  | 77 => field 6 1 160
  | 78 => publish (r 6) 5 56
  | 79 => field 6 1 168
  | 80 => publish (r 6) 5 64
  | 81 => .addSubImm .W64 .SUBS .xzr (r 10) (BitVec.ofNat 12 (period p/2)) false
  | 82 => .bCond .LS 76
  | 83 => field 6 1 104
  | 84 => publish (r 6) 13 200
  | 85 => field 6 1 112
  | 86 => publish (r 6) 13 208
  | 87 => field 6 1 120
  | 88 => publish (r 6) 13 216
  | 89 => field 6 1 128
  | 90 => publish (r 6) 13 224
  | 91 => field 6 1 136
  | 92 => publish (r 6) 13 232
  | 93 => field 6 1 144
  | 94 => publish (r 6) 13 240
  | 95 => field 6 1 152
  | 96 => publish (r 6) 13 248
  | 97 => field 6 1 160
  | 98 => publish (r 6) 13 256
  | 99 => field 6 1 168
  | 100 => publish (r 6) 13 264
  | 101 => publish .xzr 4 0
  | 102 => movZ 0 0
  | 103 => retInst
  | _ => retInst
theorem decoded (p : Preset) (i : Fin (lengthOf p)) : decode (words p)[i.val]! = some (instruction p i.val) := by
  cases p <;> decide +revert

def program (e : Env) (p : Preset) : Program := .ofWords e.base (words p).toList

structure Image (e : Env) (p : Preset) : Prop where
  offset : e.entryOffset = 0
  size : e.textBytes = 4 * lengthOf p
  prog : e.prog = program e p
  mkEvent : e.mkEvent = event

def admitted (e : Env) (m : Lantern.Reference.Memory) (a : Args) : Prop :=
  Image e a.preset ∧ Admissible (argsList a) 0 (spec.readable m a) (spec.writable m a) e m

def floatingState (s : State) := (s.vregs, s.fpsr)

def machine : Lantern.Contract.Machine Args where
  Env := Env
  Final := State
  admissible := admitted
  stack := stack
  exec := Exec
  returned e f := Returned e f ∧ floatingState f = floatingState e.state
  samePublic := SamePublic

private theorem fetch {e : Env} {p : Preset} (h : Image e p) {s : State}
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

private theorem codeAfterStore {e : Env} {p : Preset} (h : Image e p) {mem : Arm64.Memory} {out : Nat}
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

private theorem one {e : Env} {s t : State} {ev : Event} {p : Preset} {i : Fin (lengthOf p)}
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
    (hi : i < lengthOf a.preset) (op : instruction a.preset i = field dst base (addr off))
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
    (hi : i < lengthOf a.preset) (op : Instr) (hw : instruction a.preset i = op)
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
    (k : Nat) (src : Reg) (base off p n : Nat) (small : k < lengthOf a.preset) (pc : b.pc = pcAt e k)
    (op : instruction a.preset k = publish src base (addr off)) (ptr : get b base + addr off = addr p)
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
    {s : State} {k : Nat} (h : Ready e a k s) (src : Reg) (base off p n : Nat) (small : k < lengthOf a.preset)
    (op : instruction a.preset k = publish src base (addr off))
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

private theorem single {e : Env} {s t : State} {ev : Event} {p : Preset} {k : Nat}
    (hi : Image e p) (hc : e.prog.CodeLoaded s.mem) (hr : s.status = .Running)
    (hp : s.pc = pcAt e k) (lim : k < lengthOf p) (op : Instr)
    (eq : instruction p k = op)
    (noRet : isReturn op = false) (noCall : isCall op = false)
    (step : e.prog.evalInst op s = t) (observed : event op s = ev) : Fragment e s t ev := by
  apply one (i := ⟨k,lim⟩) hi hc hr hp
  all_goals simp only [eq];assumption
private theorem finish15 {e : Env} {a : Args} {m : Lantern.Reference.Memory}
    (ha : admitted e m a) (b : State) (h : Ready e a 15 b)
    (ok : Post m a 1 b.mem.read8) : Runs e m a b [quiet e 15, quiet e 16] := by
  have pc := h.pc
  have loaded : e.prog.CodeLoaded b.mem := h.mem.loaded
  let d := (put b 0 1).advancePC
  let f := d.setPC (ret e)
  have pd : d.pc = pcAt e 16 := advancePcAt (s := put b 0 1) pc
  have saved (k : Nat) (lo : 18 ≤ k) (up : k ≤ 30) : get d k = get e.state k := by
    have same : get b k = get b k := rfl
    simp only [d,getNext,getPutOther _ _ _ _ (apartReg lo up (by decide : 0 < 18)),same]
    exact h.saved k lo up
  have last : e.prog.evalInst retInst d = f := by
    rw [retStep,saved 30 (by decide) (by decide)]
    rfl
  have fetched := fetch (s := d) (i := ⟨16,by cases a.preset <;> decide⟩) ha.1 loaded pd
  rw [show instruction a.preset 16 = retInst by cases a.preset <;> rfl] at fetched
  have done := DWalk.last (s := d) (prog := e.prog) (mkEv := e.mkEvent) h.running
    fetched (by rfl) (by rw [last]; exact h.running)
  have obs : e.mkEvent retInst d = quiet e 16 := by
    rw [ha.1.mkEvent]
    exact Event.mk.injEq .. |>.mpr ⟨pd,h.sp,rfl,rfl⟩
  rw [last,obs] at done

  have third : Fragment e b d (quiet e 15) :=
    single ha.1 loaded h.running pc (by cases a.preset <;> decide) (movZ 0 1)
      (by cases a.preset <;> rfl) rfl rfl
      (movZStep e.prog b 0 1) (Event.mk.injEq .. |>.mpr ⟨pc,h.sp,rfl,rfl⟩)
  refine ⟨f,third _ _ done,⟨⟨⟨rfl,h.sp,?_,?_⟩,h.fp⟩,h.running,?_,?_⟩,?_⟩
  · intro j lo up
    exact saved j (by omega) (by omega)
  · exact saved 18 (by decide) (by decide)
  · exact h.mem.perm
  · exact h.mem.lazyOk
  · simp only [f,d,getPc,getNext,getPutSame _ 0 _ (by decide)]
    exact ok
private theorem finish102 {e : Env} {a : Args} {m : Lantern.Reference.Memory}
    (ha : admitted e m a) (b : State) (h : Ready e a 102 b)
    (ok : Post m a 0 b.mem.read8) : Runs e m a b [quiet e 102, quiet e 103] := by
  have pc := h.pc
  have loaded : e.prog.CodeLoaded b.mem := h.mem.loaded
  let d := (put b 0 0).advancePC
  let f := d.setPC (ret e)
  have pd : d.pc = pcAt e 103 := advancePcAt (s := put b 0 0) pc
  have saved (k : Nat) (lo : 18 ≤ k) (up : k ≤ 30) : get d k = get e.state k := by
    have same : get b k = get b k := rfl
    simp only [d,getNext,getPutOther _ _ _ _ (apartReg lo up (by decide : 0 < 18)),same]
    exact h.saved k lo up
  have last : e.prog.evalInst retInst d = f := by
    rw [retStep,saved 30 (by decide) (by decide)]
    rfl
  have fetched := fetch (s := d) (i := ⟨103,by cases a.preset <;> decide⟩) ha.1 loaded pd
  rw [show instruction a.preset 103 = retInst by cases a.preset <;> rfl] at fetched
  have done := DWalk.last (s := d) (prog := e.prog) (mkEv := e.mkEvent) h.running
    fetched (by rfl) (by rw [last]; exact h.running)
  have obs : e.mkEvent retInst d = quiet e 103 := by
    rw [ha.1.mkEvent]
    exact Event.mk.injEq .. |>.mpr ⟨pd,h.sp,rfl,rfl⟩
  rw [last,obs] at done

  have third : Fragment e b d (quiet e 102) :=
    single ha.1 loaded h.running pc (by cases a.preset <;> decide) (movZ 0 0)
      (by cases a.preset <;> rfl) rfl rfl
      (movZStep e.prog b 0 0) (Event.mk.injEq .. |>.mpr ⟨pc,h.sp,rfl,rfl⟩)
  refine ⟨f,third _ _ done,⟨⟨⟨rfl,h.sp,?_,?_⟩,h.fp⟩,h.running,?_,?_⟩,?_⟩
  · intro j lo up
    exact saved j (by omega) (by omega)
  · exact saved 18 (by decide) (by decide)
  · exact h.mem.perm
  · exact h.mem.lazyOk
  · simp only [f,d,getPc,getNext,getPutSame _ 0 _ (by decide)]
    exact ok
private theorem addrIn {x n i : Nat} (fit : Fits x n) (h : i < n) :
    Within x n (addr (x+i)) := by
  unfold Fits at fit
  unfold Within
  rw [BitVec.toNat_ofNat,Nat.mod_eq_of_lt (by omega)]
  omega
private theorem natEq (x y : Nat) (hx : x < 2^64) (hy : y < 2^64) :
    addr x = addr y ↔ x = y := by
  rw [← BitVec.toNat_inj,BitVec.toNat_ofNat,BitVec.toNat_ofNat,Nat.mod_eq_of_lt hx,Nat.mod_eq_of_lt hy]
def outLog (e : Env) (a : Args) := writeLog e 101 (a.out) :: quiet e 102 :: quiet e 103 :: []
def adoptLog (e : Env) (a : Args) := readLog e 83 (src a+8*0) :: writeLog e 84 (selected a+8*0) :: readLog e 85 (src a+8*1) :: writeLog e 86 (selected a+8*1) :: readLog e 87 (src a+8*2) :: writeLog e 88 (selected a+8*2) :: readLog e 89 (src a+8*3) :: writeLog e 90 (selected a+8*3) :: readLog e 91 (src a+8*4) :: writeLog e 92 (selected a+8*4) :: readLog e 93 (src a+8*5) :: writeLog e 94 (selected a+8*5) :: readLog e 95 (src a+8*6) :: writeLog e 96 (selected a+8*6) :: readLog e 97 (src a+8*7) :: writeLog e 98 (selected a+8*7) :: readLog e 99 (src a+8*8) :: writeLog e 100 (selected a+8*8) :: outLog e a
def selectLog (e : Env) (a : Args) := quiet e 81 :: quiet e 82 ::
  (if wins a then adoptLog e a else outLog e a)
def appendLog (e : Env) (a : Args) := readLog e 63 (src a+8*0) :: writeLog e 64 (dst a+8*0) :: readLog e 65 (src a+8*1) :: writeLog e 66 (dst a+8*1) :: readLog e 67 (src a+8*2) :: writeLog e 68 (dst a+8*2) :: readLog e 69 (src a+8*3) :: writeLog e 70 (dst a+8*3) :: readLog e 71 (src a+8*4) :: writeLog e 72 (dst a+8*4) :: readLog e 73 (src a+8*5) :: writeLog e 74 (dst a+8*5) :: readLog e 75 (src a+8*6) :: writeLog e 76 (dst a+8*6) :: readLog e 77 (src a+8*7) :: writeLog e 78 (dst a+8*7) :: readLog e 79 (src a+8*8) :: writeLog e 80 (dst a+8*8) :: selectLog e a
def commitLog (e : Env) (a : Args) := quiet e 61 :: writeLog e 62 (base a+8) :: appendLog e a
def bumpLog (e : Env) (rest : List Event) := quiet e 58 :: quiet e 59 :: quiet e 60 :: rest
def compareLog (e : Env) (a : Args) (i j : Nat) (rest : List Event) : Nat → List Event
  | 0 => quiet e 57 :: bumpLog e rest
  | n+1 => readLog e (21+4*j) (row a i+8*j) :: readLog e (22+4*j) (src a+8*j) ::
      quiet e (23+4*j) :: quiet e (24+4*j) ::
      (if word (previous a i) j = word a.vote j then compareLog e a i (j+1) rest n else bumpLog e rest)
def scanLog (e : Env) (a : Args) (i : Nat) : Nat → List Event
  | 0 => commitLog e a
  | n+1 => compareLog e a i 0 (scanLog e a (i+1) n) 9
def beginLog (e : Env) (a : Args) := quiet e 17 :: quiet e 18 :: quiet e 19 :: quiet e 20 :: scanLog e a 0 a.count
def roomLog (e : Env) (a : Args) := quiet e 9 :: quiet e 10 :: quiet e 11 :: quiet e 12 :: quiet e 13 :: quiet e 14 ::
  (if 72 ≤ room a then beginLog e a else [quiet e 15,quiet e 16])
def boundLog (e : Env) (a : Args) := quiet e 3 :: readLog e 4 (base a) :: readLog e 5 (base a+8) :: readLog e 6 (base a+24) :: quiet e 7 :: quiet e 8 ::
  (if a.count < bound a then roomLog e a else [quiet e 15,quiet e 16])
def footprint (e : Env) (_ : Lantern.Reference.Memory) (a : Args) := readLog e 0 (a.scratch) :: quiet e 1 :: quiet e 2 ::
  (if 1048576 ≤ a.work then boundLog e a else [quiet e 15,quiet e 16])

private theorem output {e : Env} {a : Args} {m : Lantern.Reference.Memory}
    (he : Entry m a) (ha : admitted e m a) (s101 : State) (H101 : Ready e a 101 s101)
    (x4 : get s101 4 = addr (a.out))
    {k : Nat} (ok : sufficient a) (h : Filled m a k s101.mem.read8) (n : 9 ≤ k) (w : wins a → 18 ≤ k) :
    Runs e m a s101 (outLog e a) := by
  obtain ⟨s102,step101,H102,wr,_⟩ := storeNext ha (s := s101) H101 .xzr 4 0 a.out 0
    (by cases a.preset <;> decide) rfl (by rw [x4,BitVec.add_zero]) rfl (by decide) he.outFit
    (fun _ z => allowOut ok z)
  have rest := finish102 ha _ H102 ((h.output he ok wr).finish he ok n w wr.holds)
  obtain ⟨f,walk,post⟩ := rest
  exact ⟨f,step101 _ _ (walk),post⟩

private theorem adopt {e : Env} {a : Args} {m : Lantern.Reference.Memory}
    (he : Entry m a) (ha : admitted e m a) (s83 : State) (H83 : Ready e a 83 s83)
    (x1 : get s83 1 = addr (a.body))
    (x4 : get s83 4 = addr (a.out))
    (x13 : get s83 13 = addr (a.state+ProcessEth1Data.field a.preset/4096*4096))
    (ok : sufficient a) (win : wins a) (p0 : Filled m a 9 s83.mem.read8) :
    Runs e m a s83 (adoptLog e a) := by
  have hb := he.bounds
  have hd := he.space ok
  obtain ⟨step83,H84⟩ := readStep ha (s := s83) H83 6 1 104 (src a+8*0)
    (by decide) (by cases a.preset <;> decide) rfl (by
      have bd : get s83 1 = addr a.body := by exact x1
      rw [bd,← BitVec.ofNat_add];unfold src;rw [Nat.add_assoc])
    (fun j hj => by right;left;unfold Within;rw [← BitVec.ofNat_add,BitVec.toNat_ofNat,Nat.mod_eq_of_lt (by omega)];omega)
  have val83 := p0.source he (i := 0) (by decide)
  rw [val83] at step83 H84
  let s84 := (put s83 6 (addr (word a.vote 0))).advancePC
  obtain ⟨s85,step84,H85,w84,keep84⟩ := storeNext ha (s := s84) H84 (r 6) 13 200
    (selected a+8*0) (word a.vote 0) (by cases a.preset <;> decide) rfl (by
      have l : get s83 13 = addr (a.state+ProcessEth1Data.field a.preset/4096*4096) := by exact x13
      have p : get s84 13 = addr (a.state+ProcessEth1Data.field a.preset/4096*4096) := by simp (config := {decide := true}) only [s84, getNext, getPc, getPS, getPutOther, getPutSame, l] <;> rfl
      rw [p,← BitVec.ofNat_add] <;> unfold selected;cases a.preset <;> rfl)
    rfl (by rw [← val83];exact u64At_lt ..) (by unfold Fits;omega)
    (fun _ h => allowAdopt ok win (i := 0) (by decide) h)
  have p1 := p0.adopt he ok win (i := 0) (by decide) w84
  obtain ⟨step85,H86⟩ := readStep ha (s := s85) H85 6 1 112 (src a+8*1)
    (by decide) (by cases a.preset <;> decide) rfl (by
      have bd : get s85 1 = addr a.body := by simp (config := {decide := true}) only [keep84, s84, getNext, getPutOther, x1] <;> rfl
      rw [bd,← BitVec.ofNat_add];unfold src;rw [Nat.add_assoc])
    (fun j hj => by right;left;unfold Within;rw [← BitVec.ofNat_add,BitVec.toNat_ofNat,Nat.mod_eq_of_lt (by omega)];omega)
  have val85 := p1.source he (i := 1) (by decide)
  rw [val85] at step85 H86
  let s86 := (put s85 6 (addr (word a.vote 1))).advancePC
  obtain ⟨s87,step86,H87,w86,keep86⟩ := storeNext ha (s := s86) H86 (r 6) 13 208
    (selected a+8*1) (word a.vote 1) (by cases a.preset <;> decide) rfl (by
      have l : get s85 13 = addr (a.state+ProcessEth1Data.field a.preset/4096*4096) := by simp (config := {decide := true}) only [keep84, s84, getNext, getPutOther, x13] <;> rfl
      have p : get s86 13 = addr (a.state+ProcessEth1Data.field a.preset/4096*4096) := by simp (config := {decide := true}) only [s86, getNext, getPc, getPS, getPutOther, getPutSame, l] <;> rfl
      rw [p,← BitVec.ofNat_add] <;> unfold selected;cases a.preset <;> rfl)
    rfl (by rw [← val85];exact u64At_lt ..) (by unfold Fits;omega)
    (fun _ h => allowAdopt ok win (i := 1) (by decide) h)
  have p2 := p1.adopt he ok win (i := 1) (by decide) w86
  obtain ⟨step87,H88⟩ := readStep ha (s := s87) H87 6 1 120 (src a+8*2)
    (by decide) (by cases a.preset <;> decide) rfl (by
      have bd : get s87 1 = addr a.body := by simp (config := {decide := true}) only [keep86, s86, keep84, s84, getNext, getPutOther, x1] <;> rfl
      rw [bd,← BitVec.ofNat_add];unfold src;rw [Nat.add_assoc])
    (fun j hj => by right;left;unfold Within;rw [← BitVec.ofNat_add,BitVec.toNat_ofNat,Nat.mod_eq_of_lt (by omega)];omega)
  have val87 := p2.source he (i := 2) (by decide)
  rw [val87] at step87 H88
  let s88 := (put s87 6 (addr (word a.vote 2))).advancePC
  obtain ⟨s89,step88,H89,w88,keep88⟩ := storeNext ha (s := s88) H88 (r 6) 13 216
    (selected a+8*2) (word a.vote 2) (by cases a.preset <;> decide) rfl (by
      have l : get s87 13 = addr (a.state+ProcessEth1Data.field a.preset/4096*4096) := by simp (config := {decide := true}) only [keep86, s86, keep84, s84, getNext, getPutOther, x13] <;> rfl
      have p : get s88 13 = addr (a.state+ProcessEth1Data.field a.preset/4096*4096) := by simp (config := {decide := true}) only [s88, getNext, getPc, getPS, getPutOther, getPutSame, l] <;> rfl
      rw [p,← BitVec.ofNat_add] <;> unfold selected;cases a.preset <;> rfl)
    rfl (by rw [← val87];exact u64At_lt ..) (by unfold Fits;omega)
    (fun _ h => allowAdopt ok win (i := 2) (by decide) h)
  have p3 := p2.adopt he ok win (i := 2) (by decide) w88
  obtain ⟨step89,H90⟩ := readStep ha (s := s89) H89 6 1 128 (src a+8*3)
    (by decide) (by cases a.preset <;> decide) rfl (by
      have bd : get s89 1 = addr a.body := by simp (config := {decide := true}) only [keep88, s88, keep86, s86, keep84, s84, getNext, getPutOther, x1] <;> rfl
      rw [bd,← BitVec.ofNat_add];unfold src;rw [Nat.add_assoc])
    (fun j hj => by right;left;unfold Within;rw [← BitVec.ofNat_add,BitVec.toNat_ofNat,Nat.mod_eq_of_lt (by omega)];omega)
  have val89 := p3.source he (i := 3) (by decide)
  rw [val89] at step89 H90
  let s90 := (put s89 6 (addr (word a.vote 3))).advancePC
  obtain ⟨s91,step90,H91,w90,keep90⟩ := storeNext ha (s := s90) H90 (r 6) 13 224
    (selected a+8*3) (word a.vote 3) (by cases a.preset <;> decide) rfl (by
      have l : get s89 13 = addr (a.state+ProcessEth1Data.field a.preset/4096*4096) := by simp (config := {decide := true}) only [keep88, s88, keep86, s86, keep84, s84, getNext, getPutOther, x13] <;> rfl
      have p : get s90 13 = addr (a.state+ProcessEth1Data.field a.preset/4096*4096) := by simp (config := {decide := true}) only [s90, getNext, getPc, getPS, getPutOther, getPutSame, l] <;> rfl
      rw [p,← BitVec.ofNat_add] <;> unfold selected;cases a.preset <;> rfl)
    rfl (by rw [← val89];exact u64At_lt ..) (by unfold Fits;omega)
    (fun _ h => allowAdopt ok win (i := 3) (by decide) h)
  have p4 := p3.adopt he ok win (i := 3) (by decide) w90
  obtain ⟨step91,H92⟩ := readStep ha (s := s91) H91 6 1 136 (src a+8*4)
    (by decide) (by cases a.preset <;> decide) rfl (by
      have bd : get s91 1 = addr a.body := by simp (config := {decide := true}) only [keep90, s90, keep88, s88, keep86, s86, keep84, s84, getNext, getPutOther, x1] <;> rfl
      rw [bd,← BitVec.ofNat_add];unfold src;rw [Nat.add_assoc])
    (fun j hj => by right;left;unfold Within;rw [← BitVec.ofNat_add,BitVec.toNat_ofNat,Nat.mod_eq_of_lt (by omega)];omega)
  have val91 := p4.source he (i := 4) (by decide)
  rw [val91] at step91 H92
  let s92 := (put s91 6 (addr (word a.vote 4))).advancePC
  obtain ⟨s93,step92,H93,w92,keep92⟩ := storeNext ha (s := s92) H92 (r 6) 13 232
    (selected a+8*4) (word a.vote 4) (by cases a.preset <;> decide) rfl (by
      have l : get s91 13 = addr (a.state+ProcessEth1Data.field a.preset/4096*4096) := by simp (config := {decide := true}) only [keep90, s90, keep88, s88, keep86, s86, keep84, s84, getNext, getPutOther, x13] <;> rfl
      have p : get s92 13 = addr (a.state+ProcessEth1Data.field a.preset/4096*4096) := by simp (config := {decide := true}) only [s92, getNext, getPc, getPS, getPutOther, getPutSame, l] <;> rfl
      rw [p,← BitVec.ofNat_add] <;> unfold selected;cases a.preset <;> rfl)
    rfl (by rw [← val91];exact u64At_lt ..) (by unfold Fits;omega)
    (fun _ h => allowAdopt ok win (i := 4) (by decide) h)
  have p5 := p4.adopt he ok win (i := 4) (by decide) w92
  obtain ⟨step93,H94⟩ := readStep ha (s := s93) H93 6 1 144 (src a+8*5)
    (by decide) (by cases a.preset <;> decide) rfl (by
      have bd : get s93 1 = addr a.body := by simp (config := {decide := true}) only [keep92, s92, keep90, s90, keep88, s88, keep86, s86, keep84, s84, getNext, getPutOther, x1] <;> rfl
      rw [bd,← BitVec.ofNat_add];unfold src;rw [Nat.add_assoc])
    (fun j hj => by right;left;unfold Within;rw [← BitVec.ofNat_add,BitVec.toNat_ofNat,Nat.mod_eq_of_lt (by omega)];omega)
  have val93 := p5.source he (i := 5) (by decide)
  rw [val93] at step93 H94
  let s94 := (put s93 6 (addr (word a.vote 5))).advancePC
  obtain ⟨s95,step94,H95,w94,keep94⟩ := storeNext ha (s := s94) H94 (r 6) 13 240
    (selected a+8*5) (word a.vote 5) (by cases a.preset <;> decide) rfl (by
      have l : get s93 13 = addr (a.state+ProcessEth1Data.field a.preset/4096*4096) := by simp (config := {decide := true}) only [keep92, s92, keep90, s90, keep88, s88, keep86, s86, keep84, s84, getNext, getPutOther, x13] <;> rfl
      have p : get s94 13 = addr (a.state+ProcessEth1Data.field a.preset/4096*4096) := by simp (config := {decide := true}) only [s94, getNext, getPc, getPS, getPutOther, getPutSame, l] <;> rfl
      rw [p,← BitVec.ofNat_add] <;> unfold selected;cases a.preset <;> rfl)
    rfl (by rw [← val93];exact u64At_lt ..) (by unfold Fits;omega)
    (fun _ h => allowAdopt ok win (i := 5) (by decide) h)
  have p6 := p5.adopt he ok win (i := 5) (by decide) w94
  obtain ⟨step95,H96⟩ := readStep ha (s := s95) H95 6 1 152 (src a+8*6)
    (by decide) (by cases a.preset <;> decide) rfl (by
      have bd : get s95 1 = addr a.body := by simp (config := {decide := true}) only [keep94, s94, keep92, s92, keep90, s90, keep88, s88, keep86, s86, keep84, s84, getNext, getPutOther, x1] <;> rfl
      rw [bd,← BitVec.ofNat_add];unfold src;rw [Nat.add_assoc])
    (fun j hj => by right;left;unfold Within;rw [← BitVec.ofNat_add,BitVec.toNat_ofNat,Nat.mod_eq_of_lt (by omega)];omega)
  have val95 := p6.source he (i := 6) (by decide)
  rw [val95] at step95 H96
  let s96 := (put s95 6 (addr (word a.vote 6))).advancePC
  obtain ⟨s97,step96,H97,w96,keep96⟩ := storeNext ha (s := s96) H96 (r 6) 13 248
    (selected a+8*6) (word a.vote 6) (by cases a.preset <;> decide) rfl (by
      have l : get s95 13 = addr (a.state+ProcessEth1Data.field a.preset/4096*4096) := by simp (config := {decide := true}) only [keep94, s94, keep92, s92, keep90, s90, keep88, s88, keep86, s86, keep84, s84, getNext, getPutOther, x13] <;> rfl
      have p : get s96 13 = addr (a.state+ProcessEth1Data.field a.preset/4096*4096) := by simp (config := {decide := true}) only [s96, getNext, getPc, getPS, getPutOther, getPutSame, l] <;> rfl
      rw [p,← BitVec.ofNat_add] <;> unfold selected;cases a.preset <;> rfl)
    rfl (by rw [← val95];exact u64At_lt ..) (by unfold Fits;omega)
    (fun _ h => allowAdopt ok win (i := 6) (by decide) h)
  have p7 := p6.adopt he ok win (i := 6) (by decide) w96
  obtain ⟨step97,H98⟩ := readStep ha (s := s97) H97 6 1 160 (src a+8*7)
    (by decide) (by cases a.preset <;> decide) rfl (by
      have bd : get s97 1 = addr a.body := by simp (config := {decide := true}) only [keep96, s96, keep94, s94, keep92, s92, keep90, s90, keep88, s88, keep86, s86, keep84, s84, getNext, getPutOther, x1] <;> rfl
      rw [bd,← BitVec.ofNat_add];unfold src;rw [Nat.add_assoc])
    (fun j hj => by right;left;unfold Within;rw [← BitVec.ofNat_add,BitVec.toNat_ofNat,Nat.mod_eq_of_lt (by omega)];omega)
  have val97 := p7.source he (i := 7) (by decide)
  rw [val97] at step97 H98
  let s98 := (put s97 6 (addr (word a.vote 7))).advancePC
  obtain ⟨s99,step98,H99,w98,keep98⟩ := storeNext ha (s := s98) H98 (r 6) 13 256
    (selected a+8*7) (word a.vote 7) (by cases a.preset <;> decide) rfl (by
      have l : get s97 13 = addr (a.state+ProcessEth1Data.field a.preset/4096*4096) := by simp (config := {decide := true}) only [keep96, s96, keep94, s94, keep92, s92, keep90, s90, keep88, s88, keep86, s86, keep84, s84, getNext, getPutOther, x13] <;> rfl
      have p : get s98 13 = addr (a.state+ProcessEth1Data.field a.preset/4096*4096) := by simp (config := {decide := true}) only [s98, getNext, getPc, getPS, getPutOther, getPutSame, l] <;> rfl
      rw [p,← BitVec.ofNat_add] <;> unfold selected;cases a.preset <;> rfl)
    rfl (by rw [← val97];exact u64At_lt ..) (by unfold Fits;omega)
    (fun _ h => allowAdopt ok win (i := 7) (by decide) h)
  have p8 := p7.adopt he ok win (i := 7) (by decide) w98
  obtain ⟨step99,H100⟩ := readStep ha (s := s99) H99 6 1 168 (src a+8*8)
    (by decide) (by cases a.preset <;> decide) rfl (by
      have bd : get s99 1 = addr a.body := by simp (config := {decide := true}) only [keep98, s98, keep96, s96, keep94, s94, keep92, s92, keep90, s90, keep88, s88, keep86, s86, keep84, s84, getNext, getPutOther, x1] <;> rfl
      rw [bd,← BitVec.ofNat_add];unfold src;rw [Nat.add_assoc])
    (fun j hj => by right;left;unfold Within;rw [← BitVec.ofNat_add,BitVec.toNat_ofNat,Nat.mod_eq_of_lt (by omega)];omega)
  have val99 := p8.source he (i := 8) (by decide)
  rw [val99] at step99 H100
  let s100 := (put s99 6 (addr (word a.vote 8))).advancePC
  obtain ⟨s101,step100,H101,w100,keep100⟩ := storeNext ha (s := s100) H100 (r 6) 13 264
    (selected a+8*8) (word a.vote 8) (by cases a.preset <;> decide) rfl (by
      have l : get s99 13 = addr (a.state+ProcessEth1Data.field a.preset/4096*4096) := by simp (config := {decide := true}) only [keep98, s98, keep96, s96, keep94, s94, keep92, s92, keep90, s90, keep88, s88, keep86, s86, keep84, s84, getNext, getPutOther, x13] <;> rfl
      have p : get s100 13 = addr (a.state+ProcessEth1Data.field a.preset/4096*4096) := by simp (config := {decide := true}) only [s100, getNext, getPc, getPS, getPutOther, getPutSame, l] <;> rfl
      rw [p,← BitVec.ofNat_add] <;> unfold selected;cases a.preset <;> rfl)
    rfl (by rw [← val99];exact u64At_lt ..) (by unfold Fits;omega)
    (fun _ h => allowAdopt ok win (i := 8) (by decide) h)
  have p9 := p8.adopt he ok win (i := 8) (by decide) w100
  have rest := output he ha _ H101 (by simp (config := {decide := true}) only [keep100, s100, keep98, s98, keep96, s96, keep94, s94, keep92, s92, keep90, s90, keep88, s88, keep86, s86, keep84, s84, getNext, getPutOther, x4] <;> rfl) ok p9 (by decide) (fun _ => by decide)
  obtain ⟨f,walk,post⟩ := rest
  exact ⟨f,step83 _ _ (step84 _ _ (step85 _ _ (step86 _ _ (step87 _ _ (step88 _ _ (step89 _ _ (step90 _ _ (step91 _ _ (step92 _ _ (step93 _ _ (step94 _ _ (step95 _ _ (step96 _ _ (step97 _ _ (step98 _ _ (step99 _ _ (step100 _ _ (walk)))))))))))))))))),post⟩

private theorem selectVote {e : Env} {a : Args} {m : Lantern.Reference.Memory}
    (he : Entry m a) (ha : admitted e m a) (s81 : State) (H81 : Ready e a 81 s81)
    (x1 : get s81 1 = addr (a.body))
    (x4 : get s81 4 = addr (a.out))
    (x13 : get s81 13 = addr (a.state+ProcessEth1Data.field a.preset/4096*4096))
    (x10 : get s81 10 = addr (tally a a.count))
    (ok : sufficient a) (pref : Filled m a 9 s81.mem.read8) :
    Runs e m a s81 (selectLog e a) := by
  have hb := he.bounds
  have ht := tallyBound a a.count
  let s82 := (s81.setPState (AddWithCarry64 (addr (tally a a.count)) (~~~(addr (bound a/2))) true).2).advancePC
  have step81 : Fragment e s81 s82 (quiet e 81) :=
    single ha.1 H81.mem.loaded H81.running H81.pc (by cases a.preset <;> decide)
      (.addSubImm .W64 .SUBS .xzr (r 10) (BitVec.ofNat 12 (period a.preset/2)) false) rfl rfl rfl (by
        have eval : ∀ p, e.prog.evalInst (.addSubImm .W64 .SUBS .xzr (r 10) (BitVec.ofNat 12 (period p/2)) false) s81 =
            (s81.setPState (AddWithCarry64 (get s81 10) (~~~(addr (period p/2))) true).2).advancePC := by
          intro p;cases p <;> rfl
        rw [eval,x10];rfl) (Event.mk.injEq .. |>.mpr ⟨H81.pc,H81.sp,rfl,rfl⟩)
  have H82 : Ready e a 82 s82 := H81.flags _
  have step82 : Fragment e s82 (if ¬wins a then s82.setPC (s82.pc+76) else s82.advancePC) (quiet e 82) :=
    single ha.1 H82.mem.loaded H82.running H82.pc (by cases a.preset <;> decide)
      (.bCond .LS 76) rfl rfl rfl (by
        change (if ConditionHolds .LS (AddWithCarry64 (addr (tally a a.count)) (~~~(addr (bound a/2))) true).2 then
          s82.setPC (s82.pc+76) else s82.advancePC) = _
        rw [condLS,BitVec.toNat_ofNat,BitVec.toNat_ofNat,
          Nat.mod_eq_of_lt (by omega : tally a a.count < 2^64),Nat.mod_eq_of_lt (by omega : bound a/2 < 2^64)]
        simp only [wins,Nat.not_lt,decide_eq_true_eq])
      (Event.mk.injEq .. |>.mpr ⟨H82.pc,H82.sp,rfl,rfl⟩)
  have rest : Runs e m a (if ¬wins a then s82.setPC (s82.pc+76) else s82.advancePC)
      (if wins a then adoptLog e a else outLog e a) := by
    by_cases win : wins a
    · rw [ite_eq_right (show ¬¬ wins a from fun h => h win),ite_eq_left win]
      exact adopt he ha _ H82.follow x1 x4 x13 ok win pref
    · rw [ite_eq_left win,ite_eq_right win]
      exact output he ha _ (H82.jump 76 (by decide)) x4 ok pref (by decide) (fun w => (win w).elim)
  obtain ⟨f,walk,post⟩ := rest
  exact ⟨f,step81 _ _ (step82 _ _ (walk)),post⟩

private theorem append {e : Env} {a : Args} {m : Lantern.Reference.Memory}
    (he : Entry m a) (ha : admitted e m a) (s63 : State) (H63 : Ready e a 63 s63)
    (x1 : get s63 1 = addr (a.body))
    (x4 : get s63 4 = addr (a.out))
    (x13 : get s63 13 = addr (a.state+ProcessEth1Data.field a.preset/4096*4096))
    (x5 : get s63 5 = addr (dst a))
    (x10 : get s63 10 = addr (tally a a.count))
    (ok : sufficient a) (p0 : Filled m a 0 s63.mem.read8) :
    Runs e m a s63 (appendLog e a) := by
  have hb := he.bounds
  have hd := he.space ok
  obtain ⟨step63,H64⟩ := readStep ha (s := s63) H63 6 1 104 (src a+8*0)
    (by decide) (by cases a.preset <;> decide) rfl (by
      have bd : get s63 1 = addr a.body := by exact x1
      rw [bd,← BitVec.ofNat_add];unfold src;rw [Nat.add_assoc])
    (fun j hj => by right;left;unfold Within;rw [← BitVec.ofNat_add,BitVec.toNat_ofNat,Nat.mod_eq_of_lt (by omega)];omega)
  have val63 := p0.source he (i := 0) (by decide)
  rw [val63] at step63 H64
  let s64 := (put s63 6 (addr (word a.vote 0))).advancePC
  obtain ⟨s65,step64,H65,w64,keep64⟩ := storeNext ha (s := s64) H64 (r 6) 5 0
    (dst a+8*0) (word a.vote 0) (by cases a.preset <;> decide) rfl (by
      have l : get s63 5 = addr (dst a) := by exact x5
      have p : get s64 5 = addr (dst a) := by simp (config := {decide := true}) only [s64, getNext, getPc, getPS, getPutOther, getPutSame, l] <;> rfl
      rw [p,← BitVec.ofNat_add] <;> skip)
    rfl (by rw [← val63];exact u64At_lt ..) (by unfold Fits;omega)
    (fun _ h => allowVote ok (i := 0) (by decide) h)
  have p1 := p0.append he ok (i := 0) (by decide) w64
  obtain ⟨step65,H66⟩ := readStep ha (s := s65) H65 6 1 112 (src a+8*1)
    (by decide) (by cases a.preset <;> decide) rfl (by
      have bd : get s65 1 = addr a.body := by simp (config := {decide := true}) only [keep64, s64, getNext, getPutOther, x1] <;> rfl
      rw [bd,← BitVec.ofNat_add];unfold src;rw [Nat.add_assoc])
    (fun j hj => by right;left;unfold Within;rw [← BitVec.ofNat_add,BitVec.toNat_ofNat,Nat.mod_eq_of_lt (by omega)];omega)
  have val65 := p1.source he (i := 1) (by decide)
  rw [val65] at step65 H66
  let s66 := (put s65 6 (addr (word a.vote 1))).advancePC
  obtain ⟨s67,step66,H67,w66,keep66⟩ := storeNext ha (s := s66) H66 (r 6) 5 8
    (dst a+8*1) (word a.vote 1) (by cases a.preset <;> decide) rfl (by
      have l : get s65 5 = addr (dst a) := by simp (config := {decide := true}) only [keep64, s64, getNext, getPutOther, x5] <;> rfl
      have p : get s66 5 = addr (dst a) := by simp (config := {decide := true}) only [s66, getNext, getPc, getPS, getPutOther, getPutSame, l] <;> rfl
      rw [p,← BitVec.ofNat_add] <;> skip)
    rfl (by rw [← val65];exact u64At_lt ..) (by unfold Fits;omega)
    (fun _ h => allowVote ok (i := 1) (by decide) h)
  have p2 := p1.append he ok (i := 1) (by decide) w66
  obtain ⟨step67,H68⟩ := readStep ha (s := s67) H67 6 1 120 (src a+8*2)
    (by decide) (by cases a.preset <;> decide) rfl (by
      have bd : get s67 1 = addr a.body := by simp (config := {decide := true}) only [keep66, s66, keep64, s64, getNext, getPutOther, x1] <;> rfl
      rw [bd,← BitVec.ofNat_add];unfold src;rw [Nat.add_assoc])
    (fun j hj => by right;left;unfold Within;rw [← BitVec.ofNat_add,BitVec.toNat_ofNat,Nat.mod_eq_of_lt (by omega)];omega)
  have val67 := p2.source he (i := 2) (by decide)
  rw [val67] at step67 H68
  let s68 := (put s67 6 (addr (word a.vote 2))).advancePC
  obtain ⟨s69,step68,H69,w68,keep68⟩ := storeNext ha (s := s68) H68 (r 6) 5 16
    (dst a+8*2) (word a.vote 2) (by cases a.preset <;> decide) rfl (by
      have l : get s67 5 = addr (dst a) := by simp (config := {decide := true}) only [keep66, s66, keep64, s64, getNext, getPutOther, x5] <;> rfl
      have p : get s68 5 = addr (dst a) := by simp (config := {decide := true}) only [s68, getNext, getPc, getPS, getPutOther, getPutSame, l] <;> rfl
      rw [p,← BitVec.ofNat_add] <;> skip)
    rfl (by rw [← val67];exact u64At_lt ..) (by unfold Fits;omega)
    (fun _ h => allowVote ok (i := 2) (by decide) h)
  have p3 := p2.append he ok (i := 2) (by decide) w68
  obtain ⟨step69,H70⟩ := readStep ha (s := s69) H69 6 1 128 (src a+8*3)
    (by decide) (by cases a.preset <;> decide) rfl (by
      have bd : get s69 1 = addr a.body := by simp (config := {decide := true}) only [keep68, s68, keep66, s66, keep64, s64, getNext, getPutOther, x1] <;> rfl
      rw [bd,← BitVec.ofNat_add];unfold src;rw [Nat.add_assoc])
    (fun j hj => by right;left;unfold Within;rw [← BitVec.ofNat_add,BitVec.toNat_ofNat,Nat.mod_eq_of_lt (by omega)];omega)
  have val69 := p3.source he (i := 3) (by decide)
  rw [val69] at step69 H70
  let s70 := (put s69 6 (addr (word a.vote 3))).advancePC
  obtain ⟨s71,step70,H71,w70,keep70⟩ := storeNext ha (s := s70) H70 (r 6) 5 24
    (dst a+8*3) (word a.vote 3) (by cases a.preset <;> decide) rfl (by
      have l : get s69 5 = addr (dst a) := by simp (config := {decide := true}) only [keep68, s68, keep66, s66, keep64, s64, getNext, getPutOther, x5] <;> rfl
      have p : get s70 5 = addr (dst a) := by simp (config := {decide := true}) only [s70, getNext, getPc, getPS, getPutOther, getPutSame, l] <;> rfl
      rw [p,← BitVec.ofNat_add] <;> skip)
    rfl (by rw [← val69];exact u64At_lt ..) (by unfold Fits;omega)
    (fun _ h => allowVote ok (i := 3) (by decide) h)
  have p4 := p3.append he ok (i := 3) (by decide) w70
  obtain ⟨step71,H72⟩ := readStep ha (s := s71) H71 6 1 136 (src a+8*4)
    (by decide) (by cases a.preset <;> decide) rfl (by
      have bd : get s71 1 = addr a.body := by simp (config := {decide := true}) only [keep70, s70, keep68, s68, keep66, s66, keep64, s64, getNext, getPutOther, x1] <;> rfl
      rw [bd,← BitVec.ofNat_add];unfold src;rw [Nat.add_assoc])
    (fun j hj => by right;left;unfold Within;rw [← BitVec.ofNat_add,BitVec.toNat_ofNat,Nat.mod_eq_of_lt (by omega)];omega)
  have val71 := p4.source he (i := 4) (by decide)
  rw [val71] at step71 H72
  let s72 := (put s71 6 (addr (word a.vote 4))).advancePC
  obtain ⟨s73,step72,H73,w72,keep72⟩ := storeNext ha (s := s72) H72 (r 6) 5 32
    (dst a+8*4) (word a.vote 4) (by cases a.preset <;> decide) rfl (by
      have l : get s71 5 = addr (dst a) := by simp (config := {decide := true}) only [keep70, s70, keep68, s68, keep66, s66, keep64, s64, getNext, getPutOther, x5] <;> rfl
      have p : get s72 5 = addr (dst a) := by simp (config := {decide := true}) only [s72, getNext, getPc, getPS, getPutOther, getPutSame, l] <;> rfl
      rw [p,← BitVec.ofNat_add] <;> skip)
    rfl (by rw [← val71];exact u64At_lt ..) (by unfold Fits;omega)
    (fun _ h => allowVote ok (i := 4) (by decide) h)
  have p5 := p4.append he ok (i := 4) (by decide) w72
  obtain ⟨step73,H74⟩ := readStep ha (s := s73) H73 6 1 144 (src a+8*5)
    (by decide) (by cases a.preset <;> decide) rfl (by
      have bd : get s73 1 = addr a.body := by simp (config := {decide := true}) only [keep72, s72, keep70, s70, keep68, s68, keep66, s66, keep64, s64, getNext, getPutOther, x1] <;> rfl
      rw [bd,← BitVec.ofNat_add];unfold src;rw [Nat.add_assoc])
    (fun j hj => by right;left;unfold Within;rw [← BitVec.ofNat_add,BitVec.toNat_ofNat,Nat.mod_eq_of_lt (by omega)];omega)
  have val73 := p5.source he (i := 5) (by decide)
  rw [val73] at step73 H74
  let s74 := (put s73 6 (addr (word a.vote 5))).advancePC
  obtain ⟨s75,step74,H75,w74,keep74⟩ := storeNext ha (s := s74) H74 (r 6) 5 40
    (dst a+8*5) (word a.vote 5) (by cases a.preset <;> decide) rfl (by
      have l : get s73 5 = addr (dst a) := by simp (config := {decide := true}) only [keep72, s72, keep70, s70, keep68, s68, keep66, s66, keep64, s64, getNext, getPutOther, x5] <;> rfl
      have p : get s74 5 = addr (dst a) := by simp (config := {decide := true}) only [s74, getNext, getPc, getPS, getPutOther, getPutSame, l] <;> rfl
      rw [p,← BitVec.ofNat_add] <;> skip)
    rfl (by rw [← val73];exact u64At_lt ..) (by unfold Fits;omega)
    (fun _ h => allowVote ok (i := 5) (by decide) h)
  have p6 := p5.append he ok (i := 5) (by decide) w74
  obtain ⟨step75,H76⟩ := readStep ha (s := s75) H75 6 1 152 (src a+8*6)
    (by decide) (by cases a.preset <;> decide) rfl (by
      have bd : get s75 1 = addr a.body := by simp (config := {decide := true}) only [keep74, s74, keep72, s72, keep70, s70, keep68, s68, keep66, s66, keep64, s64, getNext, getPutOther, x1] <;> rfl
      rw [bd,← BitVec.ofNat_add];unfold src;rw [Nat.add_assoc])
    (fun j hj => by right;left;unfold Within;rw [← BitVec.ofNat_add,BitVec.toNat_ofNat,Nat.mod_eq_of_lt (by omega)];omega)
  have val75 := p6.source he (i := 6) (by decide)
  rw [val75] at step75 H76
  let s76 := (put s75 6 (addr (word a.vote 6))).advancePC
  obtain ⟨s77,step76,H77,w76,keep76⟩ := storeNext ha (s := s76) H76 (r 6) 5 48
    (dst a+8*6) (word a.vote 6) (by cases a.preset <;> decide) rfl (by
      have l : get s75 5 = addr (dst a) := by simp (config := {decide := true}) only [keep74, s74, keep72, s72, keep70, s70, keep68, s68, keep66, s66, keep64, s64, getNext, getPutOther, x5] <;> rfl
      have p : get s76 5 = addr (dst a) := by simp (config := {decide := true}) only [s76, getNext, getPc, getPS, getPutOther, getPutSame, l] <;> rfl
      rw [p,← BitVec.ofNat_add] <;> skip)
    rfl (by rw [← val75];exact u64At_lt ..) (by unfold Fits;omega)
    (fun _ h => allowVote ok (i := 6) (by decide) h)
  have p7 := p6.append he ok (i := 6) (by decide) w76
  obtain ⟨step77,H78⟩ := readStep ha (s := s77) H77 6 1 160 (src a+8*7)
    (by decide) (by cases a.preset <;> decide) rfl (by
      have bd : get s77 1 = addr a.body := by simp (config := {decide := true}) only [keep76, s76, keep74, s74, keep72, s72, keep70, s70, keep68, s68, keep66, s66, keep64, s64, getNext, getPutOther, x1] <;> rfl
      rw [bd,← BitVec.ofNat_add];unfold src;rw [Nat.add_assoc])
    (fun j hj => by right;left;unfold Within;rw [← BitVec.ofNat_add,BitVec.toNat_ofNat,Nat.mod_eq_of_lt (by omega)];omega)
  have val77 := p7.source he (i := 7) (by decide)
  rw [val77] at step77 H78
  let s78 := (put s77 6 (addr (word a.vote 7))).advancePC
  obtain ⟨s79,step78,H79,w78,keep78⟩ := storeNext ha (s := s78) H78 (r 6) 5 56
    (dst a+8*7) (word a.vote 7) (by cases a.preset <;> decide) rfl (by
      have l : get s77 5 = addr (dst a) := by simp (config := {decide := true}) only [keep76, s76, keep74, s74, keep72, s72, keep70, s70, keep68, s68, keep66, s66, keep64, s64, getNext, getPutOther, x5] <;> rfl
      have p : get s78 5 = addr (dst a) := by simp (config := {decide := true}) only [s78, getNext, getPc, getPS, getPutOther, getPutSame, l] <;> rfl
      rw [p,← BitVec.ofNat_add] <;> skip)
    rfl (by rw [← val77];exact u64At_lt ..) (by unfold Fits;omega)
    (fun _ h => allowVote ok (i := 7) (by decide) h)
  have p8 := p7.append he ok (i := 7) (by decide) w78
  obtain ⟨step79,H80⟩ := readStep ha (s := s79) H79 6 1 168 (src a+8*8)
    (by decide) (by cases a.preset <;> decide) rfl (by
      have bd : get s79 1 = addr a.body := by simp (config := {decide := true}) only [keep78, s78, keep76, s76, keep74, s74, keep72, s72, keep70, s70, keep68, s68, keep66, s66, keep64, s64, getNext, getPutOther, x1] <;> rfl
      rw [bd,← BitVec.ofNat_add];unfold src;rw [Nat.add_assoc])
    (fun j hj => by right;left;unfold Within;rw [← BitVec.ofNat_add,BitVec.toNat_ofNat,Nat.mod_eq_of_lt (by omega)];omega)
  have val79 := p8.source he (i := 8) (by decide)
  rw [val79] at step79 H80
  let s80 := (put s79 6 (addr (word a.vote 8))).advancePC
  obtain ⟨s81,step80,H81,w80,keep80⟩ := storeNext ha (s := s80) H80 (r 6) 5 64
    (dst a+8*8) (word a.vote 8) (by cases a.preset <;> decide) rfl (by
      have l : get s79 5 = addr (dst a) := by simp (config := {decide := true}) only [keep78, s78, keep76, s76, keep74, s74, keep72, s72, keep70, s70, keep68, s68, keep66, s66, keep64, s64, getNext, getPutOther, x5] <;> rfl
      have p : get s80 5 = addr (dst a) := by simp (config := {decide := true}) only [s80, getNext, getPc, getPS, getPutOther, getPutSame, l] <;> rfl
      rw [p,← BitVec.ofNat_add] <;> skip)
    rfl (by rw [← val79];exact u64At_lt ..) (by unfold Fits;omega)
    (fun _ h => allowVote ok (i := 8) (by decide) h)
  have p9 := p8.append he ok (i := 8) (by decide) w80
  have rest := selectVote he ha _ H81 (by simp (config := {decide := true}) only [keep80, s80, keep78, s78, keep76, s76, keep74, s74, keep72, s72, keep70, s70, keep68, s68, keep66, s66, keep64, s64, getNext, getPutOther, x1] <;> rfl) (by simp (config := {decide := true}) only [keep80, s80, keep78, s78, keep76, s76, keep74, s74, keep72, s72, keep70, s70, keep68, s68, keep66, s66, keep64, s64, getNext, getPutOther, x4] <;> rfl) (by simp (config := {decide := true}) only [keep80, s80, keep78, s78, keep76, s76, keep74, s74, keep72, s72, keep70, s70, keep68, s68, keep66, s66, keep64, s64, getNext, getPutOther, x13] <;> rfl) (by simp (config := {decide := true}) only [keep80, s80, keep78, s78, keep76, s76, keep74, s74, keep72, s72, keep70, s70, keep68, s68, keep66, s66, keep64, s64, getNext, getPutOther, x10] <;> rfl) ok p9
  obtain ⟨f,walk,post⟩ := rest
  exact ⟨f,step63 _ _ (step64 _ _ (step65 _ _ (step66 _ _ (step67 _ _ (step68 _ _ (step69 _ _ (step70 _ _ (step71 _ _ (step72 _ _ (step73 _ _ (step74 _ _ (step75 _ _ (step76 _ _ (step77 _ _ (step78 _ _ (step79 _ _ (step80 _ _ (walk)))))))))))))))))),post⟩

private theorem commit {e : Env} {a : Args} {m : Lantern.Reference.Memory}
    (he : Entry m a) (ha : admitted e m a) (s61 : State) (H61 : Ready e a 61 s61)
    (x1 : get s61 1 = addr (a.body))
    (x4 : get s61 4 = addr (a.out))
    (x13 : get s61 13 = addr (a.state+ProcessEth1Data.field a.preset/4096*4096))
    (x5 : get s61 5 = addr (dst a))
    (x10 : get s61 10 = addr (tally a a.count))
    (x9 : get s61 9 = addr (a.count))
    (mem : s61.mem.read8 = m) (ok : sufficient a) :
    Runs e m a s61 (commitLog e a) := by
  have hb := he.bounds
  let s62 := (put s61 9 (addr (a.count+1))).advancePC
  obtain ⟨step61,H62⟩ := logicalStep ha (s := s61) H61 9 (addr (a.count+1))
    (by decide) (by cases a.preset <;> decide) (immOp .ADD 9 9 1) rfl (by
      change (put s61 9 (AddWithCarry64 (get s61 9) 1 false).1).advancePC = _
      rw [addWithCarry64_false_res,x9];simp only [addr,BitVec.ofNat_add];rfl)
    (Event.mk.injEq .. |>.mpr ⟨H61.pc,H61.sp,rfl,rfl⟩) rfl rfl
  obtain ⟨s63,step62,H63,w62,keep62⟩ := storeNext ha (s := s62) H62 (r 9) 13
    280 (base a+8) (a.count+1) (by cases a.preset <;> decide) rfl (by
      have high : get s62 13 = addr (a.state+ProcessEth1Data.field a.preset/4096*4096) := by simp (config := {decide := true}) only [s62, getNext, getPc, getPS, getPutOther, getPutSame, x13] <;> rfl
      rw [high,← BitVec.ofNat_add];unfold base;cases a.preset <;> rfl)
    rfl (by omega) (by unfold Fits;omega) (fun _ h => allowCount ok h)
  change Write s61.mem.read8 _ _ _ at w62
  rw [mem] at w62
  have rest := append he ha _ H63 (by simp (config := {decide := true}) only [keep62, s62, getNext, getPutOther, x1] <;> rfl) (by simp (config := {decide := true}) only [keep62, s62, getNext, getPutOther, x4] <;> rfl) (by simp (config := {decide := true}) only [keep62, s62, getNext, getPutOther, x13] <;> rfl) (by simp (config := {decide := true}) only [keep62, s62, getNext, getPutOther, x5] <;> rfl) (by simp (config := {decide := true}) only [keep62, s62, getNext, getPutOther, x10] <;> rfl) ok (start ok w62)
  obtain ⟨f,walk,post⟩ := rest
  exact ⟨f,step61 _ _ (step62 _ _ (walk)),post⟩
private structure Loop (m : Lantern.Reference.Memory) (a : Args) (i total rem : Nat) (s : State) : Prop where
  mem : s.mem.read8 = m
  body : get s 1 = addr a.body
  out : get s 4 = addr a.out
  high : get s 13 = addr (a.state+ProcessEth1Data.field a.preset/4096*4096)
  count : get s 9 = addr a.count
  pos : get s 5 = addr (row a i)
  tally : get s 10 = addr total
  left : get s 11 = addr rem

private theorem roundOps (p : Preset) {j : Nat} (hj : j < 9) :
    instruction p (21+4*j) = field 6 5 (addr (8*j)) ∧
    instruction p (21+4*j+1) = field 7 1 (addr (104+8*j)) ∧
    instruction p (21+4*j+2) = regOp .SUBS .xzr (r 6) (r 7) ∧
    instruction p (21+4*j+3) = .bCond .NE (addr (136-16*j)) := by
  have : j = 0 ∨ j = 1 ∨ j = 2 ∨ j = 3 ∨ j = 4 ∨ j = 5 ∨ j = 6 ∨ j = 7 ∨ j = 8 := by omega
  rcases this with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> exact ⟨rfl,rfl,rfl,rfl⟩

private theorem compareWords {e : Env} {a : Args} {m : Lantern.Reference.Memory}
    (he : Entry m a) (ha : admitted e m a) {i rem : Nat} (hi : i < a.count)
    (rest : List Event)
    (cont : ∀ t, Ready e a 58 t → Loop m a i (tally a (i+1)) rem t →
        Runs e m a t (bumpLog e rest))
    (n j : Nat) (size : j+n = 9) (s : State) (h : Ready e a (21+4*j) s)
    (l : Loop m a i (tally a i) rem s)
    (agree : ∀ k, k < j → word (previous a i) k = word a.vote k) :
    Runs e m a s (compareLog e a i j rest n) := by
  induction n generalizing j s with
  | zero =>
    have eq : j = 9 := by omega
    subst j
    have hit : same a i := allWords.mpr agree
    have v : tally a (i+1) = tally a i+1 := by rw [tally,ite_eq_left hit]
    have H57 : Ready e a 57 s := h
    obtain ⟨st,h'⟩ := logicalStep ha (s := s) H57 10 (addr (tally a i+1))
      (by decide) (by unfold lengthOf;decide) (immOp .ADD 10 10 1) rfl (by
        change (put s 10 (AddWithCarry64 (get s 10) 1 false).1).advancePC = _
        rw [addWithCarry64_false_res,l.tally];simp only [addr,BitVec.ofNat_add];rfl)
      (Event.mk.injEq .. |>.mpr ⟨H57.pc,h.sp,rfl,rfl⟩) rfl rfl
    obtain ⟨f,walk,post⟩ := cont _ h' ⟨l.mem,l.body,l.out,l.high,l.count,l.pos,by rw [v];rfl,l.left⟩
    exact ⟨f,st _ _ walk,post⟩
  | succ n ih =>
    have hj : j < 9 := by omega
    have hb := he.bounds
    have hr := he.rowBounds hi
    obtain ⟨op1,op2,op3,op4⟩ := roundOps a.preset hj
    obtain ⟨st1,h1⟩ := readStep ha (s := s) h 6 5 (8*j) (row a i+8*j) (by decide)
      (by unfold lengthOf;omega) op1 (by rw [l.pos,← BitVec.ofNat_add])
      (by intro k hk;left;unfold Within;rw [← BitVec.ofNat_add,BitVec.toNat_ofNat,Nat.mod_eq_of_lt (by omega)];omega)
    rw [l.mem,he.rowWord hi hj] at st1 h1
    let x := word (previous a i) j
    let y := word a.vote j
    let s1 := (put s 6 (addr x)).advancePC
    obtain ⟨st2,h2⟩ := readStep ha (s := s1) h1 7 1 (104+8*j) (src a+8*j) (by decide)
      (by unfold lengthOf;omega) op2 (by
        have body : get s1 1 = addr a.body := l.body
        rw [body,← BitVec.ofNat_add];unfold src;rw [Nat.add_assoc])
      (by intro k hk;right;left;unfold Within;rw [← BitVec.ofNat_add,BitVec.toNat_ofNat,Nat.mod_eq_of_lt (by omega)];omega)
    have mem1 : s1.mem.read8 = m := l.mem
    rw [mem1,he.voteWord hj] at st2 h2
    let s2 := (put s1 7 (addr y)).advancePC
    let s3 := (s2.setPState (AddWithCarry64 (addr x) (~~~(addr y)) true).2).advancePC
    have st3 : Fragment e s2 s3 (quiet e (21+4*j+2)) :=
      single ha.1 h2.mem.loaded h2.running h2.pc (by unfold lengthOf;omega)
        _ op3 rfl rfl (by rw [cmpStep];rfl) (Event.mk.injEq .. |>.mpr ⟨h2.pc,h2.sp,rfl,rfl⟩)
    have h3 : Ready e a (21+4*j+3) s3 := h2.flags _
    let off := addr (136-16*j)
    have hx : x < 2^64 := by unfold x;rw [← he.rowWord hi hj];exact u64At_lt ..
    have hy : y < 2^64 := by unfold y;rw [← he.voteWord hj];exact u64At_lt ..
    have st4 : Fragment e s3 (if x = y then s3.advancePC else s3.setPC (s3.pc+off))
        (quiet e (21+4*j+3)) :=
      single ha.1 h3.mem.loaded h3.running h3.pc (by unfold lengthOf;omega)
        _ op4 rfl rfl (by
          change (if !ConditionHolds .EQ (AddWithCarry64 (addr x) (~~~(addr y)) true).2 then
              s3.setPC (s3.pc+off) else s3.advancePC) = _
          rw [condEQ];simp only [Bool.not_eq_true',decide_eq_false_iff_not,natEq x y hx hy,ite_not])
        (Event.mk.injEq .. |>.mpr ⟨h3.pc,h3.sp,rfl,rfl⟩)
    have tail : Runs e m a (if x = y then s3.advancePC else s3.setPC (s3.pc+off))
        (if x = y then compareLog e a i (j+1) rest n else bumpLog e rest) := by
      by_cases eq : x = y
      · rw [ite_eq_left eq,ite_eq_left eq]
        have pc : Ready e a (21+4*(j+1)) s3.advancePC := by
          rw [show 21+4*(j+1) = 21+4*j+3+1 by omega];exact h3.follow
        apply ih (j+1) (by omega) _ pc ⟨l.mem,l.body,l.out,l.high,l.count,l.pos,l.tally,l.left⟩
        intro k hk
        by_cases ke : k = j
        · subst k;exact eq
        · exact agree k (by omega)
      · rw [ite_eq_right eq,ite_eq_right eq]
        have miss : ¬same a i := fun same => eq (allWords.mp same j hj)
        have jump : addr (4*(21+4*j+3)) + off = addr (4*58) := by
          unfold off;rw [← BitVec.ofNat_add];congr 1;omega
        apply cont _ (h3.jump _ jump)
        rw [tally,ite_eq_right miss]
        exact ⟨l.mem,l.body,l.out,l.high,l.count,l.pos,l.tally,l.left⟩
    obtain ⟨f,walk,post⟩ := tail
    simp only [compareLog,show 22+4*j = 21+4*j+1 by omega,show 23+4*j = 21+4*j+2 by omega,
      show 24+4*j = 21+4*j+3 by omega]
    exact ⟨f,st1 _ _ (st2 _ _ (st3 _ _ (st4 _ _ walk))),post⟩
private theorem scan {e : Env} {a : Args} {m : Lantern.Reference.Memory}
    (he : Entry m a) (ha : admitted e m a) (ok : sufficient a)
    (n i : Nat) (count : i+n = a.count) (s : State) (h : Ready e a (if n = 0 then 61 else 21) s)
    (l : Loop m a i (tally a i) n s) : Runs e m a s (scanLog e a i n) := by
  induction n generalizing i s with
  | zero =>
    have eq : i = a.count := by omega
    subst i
    exact commit he ha _ h l.body l.out l.high l.pos l.tally l.count l.mem ok
  | succ n ih =>
    rw [scanLog]
    refine compareWords he ha (rem := n+1) (i := i) (by omega) _ ?_ 9 0 rfl s h l (by intros;omega)
    intro s58 H58 u
    have hb := he.bounds
    let s59 := (put s58 5 (addr (row a (i+1)))).advancePC
    obtain ⟨step58,H59⟩ := logicalStep ha (s := s58) H58 5 (addr (row a (i+1)))
      (by decide) (by cases a.preset <;> decide) (immOp .ADD 5 5 72) rfl (by
        change (put s58 5 (AddWithCarry64 (get s58 5) 72 false).1).advancePC = _
        rw [addWithCarry64_false_res,u.pos,show row a (i+1) = row a i+72 by unfold row;omega];unfold addr;rw [BitVec.ofNat_add];rfl)
      (Event.mk.injEq .. |>.mpr ⟨H58.pc,H58.sp,rfl,rfl⟩) rfl rfl
    let s60 := (put s59 11 (addr (n))).advancePC
    obtain ⟨step59,H60⟩ := logicalStep ha (s := s59) H59 11 (addr (n))
      (by decide) (by cases a.preset <;> decide) (immOp .SUB 11 11 1) rfl (by
        change (put s59 11 (AddWithCarry64 (get s59 11) (~~~1) true).1).advancePC = _
        have rem : get s59 11 = addr (n+1) := u.left
        rw [subResult,rem];unfold addr;rw [BitVec.ofNat_add];simp [BitVec.add_sub_cancel])
      (Event.mk.injEq .. |>.mpr ⟨H59.pc,H59.sp,rfl,rfl⟩) rfl rfl
    have step60 : Fragment e s60 (if n = 0 then s60.advancePC else s60.setPC (s60.pc+(-156))) (quiet e 60) :=
      single ha.1 H60.mem.loaded H60.running H60.pc (by unfold lengthOf;decide)
        (.cbz .W64 true (r 11) (-156)) rfl rfl rfl (by
          change (if !(addr n == 0) then s60.setPC (s60.pc+(-156)) else s60.advancePC) = _
          have zero : addr n = 0 ↔ n = 0 := natEq n 0 (by omega) (by decide)
          simp only [Bool.not_eq_true',beq_eq_false_iff_ne,ne_eq,zero,ite_not])
        (Event.mk.injEq .. |>.mpr ⟨H60.pc,H60.sp,rfl,rfl⟩)
    have rest : Runs e m a (if n = 0 then s60.advancePC else s60.setPC (s60.pc+(-156)))
        (scanLog e a (i+1) n) := by
      apply ih _ (by omega)
      · split
        · exact H60.follow
        · exact H60.jump (-156) (by decide)
      · split <;> exact ⟨u.mem,u.body,u.out,u.high,u.count,rfl,u.tally,rfl⟩
    obtain ⟨f,walk,post⟩ := rest
    exact ⟨f,step58 _ _ (step59 _ _ (step60 _ _ (walk))),post⟩

private theorem beginScan {e : Env} {a : Args} {m : Lantern.Reference.Memory}
    (he : Entry m a) (ha : admitted e m a) (s17 : State) (H17 : Ready e a 17 s17)
    (x0 : get s17 0 = addr (a.state))
    (x1 : get s17 1 = addr (a.body))
    (x4 : get s17 4 = addr (a.out))
    (x13 : get s17 13 = addr (a.state+ProcessEth1Data.field a.preset/4096*4096))
    (x5 : get s17 5 = addr (a.start))
    (x9 : get s17 9 = addr (a.count))
    (mem : s17.mem.read8 = m) (ok : sufficient a) :
    Runs e m a s17 (beginLog e a) := by
  let s18 := (put s17 5 (addr (row a 0))).advancePC
  obtain ⟨step17,H18⟩ := logicalStep ha (s := s17) H17 5 (addr (row a 0))
    (by decide) (by cases a.preset <;> decide) (regOp .ADD (r 5) (r 0) (r 5)) rfl (by rw [addRegStep,x0,x5,← BitVec.ofNat_add];rfl)
    (Event.mk.injEq .. |>.mpr ⟨H17.pc,H17.sp,rfl,rfl⟩) rfl rfl
  let s19 := (put s18 10 (addr (1))).advancePC
  obtain ⟨step18,H19⟩ := logicalStep ha (s := s18) H18 10 (addr (1))
    (by decide) (by cases a.preset <;> decide) (movZ 10 1) rfl (by rw [movZStep];rfl)
    (Event.mk.injEq .. |>.mpr ⟨H18.pc,H18.sp,rfl,rfl⟩) rfl rfl
  let s20 := (put s19 11 (addr (a.count))).advancePC
  obtain ⟨step19,H20⟩ := logicalStep ha (s := s19) H19 11 (addr (a.count))
    (by decide) (by cases a.preset <;> decide) (.logicalShift .W64 .ORR (r 11) .xzr (r 9) .LSL 0) rfl (by
      have count : get s19 9 = addr a.count := x9
      have eq : e.prog.evalInst (.logicalShift .W64 .ORR (r 11) .xzr (r 9) .LSL 0) s19 =
          (put s19 11 (get s19 9)).advancePC := by
        change (put s19 11 ((0 : BitVec 64) ||| (get s19 9 <<< 0))).advancePC = _
        simp
      rw [eq,count])
    (Event.mk.injEq .. |>.mpr ⟨H19.pc,H19.sp,rfl,rfl⟩) rfl rfl
  have hb := he.bounds
  have step20 : Fragment e s20 (if a.count = 0 then s20.setPC (s20.pc+164) else s20.advancePC) (quiet e 20) :=
    single ha.1 H20.mem.loaded H20.running H20.pc (by unfold lengthOf;decide)
      (.cbz .W64 false (r 11) 164) rfl rfl rfl (by
        change (if addr a.count == 0 then s20.setPC (s20.pc+164) else s20.advancePC) = _
        have zero : addr a.count = 0 ↔ a.count = 0 := natEq a.count 0 (by omega) (by decide)
        simp only [beq_iff_eq,zero])
      (Event.mk.injEq .. |>.mpr ⟨H20.pc,H20.sp,rfl,rfl⟩)
  have rest : Runs e m a (if a.count = 0 then s20.setPC (s20.pc+164) else s20.advancePC)
      (scanLog e a 0 a.count) := by
    apply scan he ha ok _ _ (by omega)
    · split
      · exact H20.jump 164 (by decide)
      · exact H20.follow
    · split <;> exact ⟨mem,x1,x4,x13,x9,rfl,rfl,rfl⟩
  obtain ⟨f,walk,post⟩ := rest
  exact ⟨f,step17 _ _ (step18 _ _ (step19 _ _ (step20 _ _ (walk)))),post⟩

private theorem checkRoom {e : Env} {a : Args} {m : Lantern.Reference.Memory}
    (he : Entry m a) (ha : admitted e m a) (s9 : State) (H9 : Ready e a 9 s9)
    (x0 : get s9 0 = addr (a.state))
    (x1 : get s9 1 = addr (a.body))
    (x4 : get s9 4 = addr (a.out))
    (x13 : get s9 13 = addr (a.state+ProcessEth1Data.field a.preset/4096*4096))
    (x5 : get s9 5 = addr (a.start))
    (x9 : get s9 9 = addr (a.count))
    (x6 : get s9 6 = addr (a.next))
    (mem : s9.mem.read8 = m) (work : 1048576 ≤ a.work) (cap : a.count < bound a) :
    Runs e m a s9 (roomLog e a) := by
  have hb := he.bounds
  let s10 := (put s9 6 (addr (a.next-a.start))).advancePC
  obtain ⟨step9,H10⟩ := logicalStep ha (s := s9) H9 6 (addr (a.next-a.start))
    (by decide) (by cases a.preset <;> decide) (regOp .SUB (r 6) (r 6) (r 5)) rfl (by
      rw [subRegStep,x6,x5]
      have := he.live
      have eq : a.next = (a.next-a.start)+a.start := by omega
      exact congrArg (fun x => (put s9 6 x).advancePC) (by
        conv => lhs;lhs;rw [eq]
        unfold addr;rw [BitVec.ofNat_add,BitVec.add_sub_cancel]))
    (Event.mk.injEq .. |>.mpr ⟨H9.pc,H9.sp,rfl,rfl⟩) rfl rfl
  let s11 := (put s10 7 (addr (72))).advancePC
  obtain ⟨step10,H11⟩ := logicalStep ha (s := s10) H10 7 (addr (72))
    (by decide) (by cases a.preset <;> decide) (movZ 7 72) rfl (by rw [movZStep];rfl)
    (Event.mk.injEq .. |>.mpr ⟨H10.pc,H10.sp,rfl,rfl⟩) rfl rfl
  let s12 := (put s11 8 (addr (a.count*72))).advancePC
  obtain ⟨step11,H12⟩ := logicalStep ha (s := s11) H11 8 (addr (a.count*72))
    (by decide) (by cases a.preset <;> decide) (.dataProc3 .W64 .MADD (r 8) (r 9) (r 7) .xzr) rfl (by
      change (put s11 8 (0 + get s11 9 * get s11 7)).advancePC = _
      have v : get s11 9 = addr a.count := x9
      rw [v,show get s11 7 = addr 72 from rfl];simp [addr,BitVec.ofNat_mul])
    (Event.mk.injEq .. |>.mpr ⟨H11.pc,H11.sp,rfl,rfl⟩) rfl rfl
  let s13 := (put s12 6 (addr (room a))).advancePC
  obtain ⟨step12,H13⟩ := logicalStep ha (s := s12) H12 6 (addr (room a))
    (by decide) (by cases a.preset <;> decide) (regOp .SUB (r 6) (r 6) (r 8)) rfl (by
      rw [subRegStep,show get s12 6 = addr (a.next-a.start) from rfl,show get s12 8 = addr (a.count*72) from rfl]
      have := he.live
      have eq : a.next-a.start = room a+a.count*72 := by unfold room;omega
      rw [eq];unfold addr;rw [BitVec.ofNat_add,BitVec.add_sub_cancel])
    (Event.mk.injEq .. |>.mpr ⟨H12.pc,H12.sp,rfl,rfl⟩) rfl rfl
  let s14 := (s13.setPState (AddWithCarry64 (addr (room a)) (~~~(addr (72))) true).2).advancePC
  have step13 : Fragment e s13 s14 (quiet e 13) :=
    single ha.1 H13.mem.loaded H13.running H13.pc (by cases a.preset <;> decide)
      (regOp .SUBS .xzr (r 6) (r 7)) rfl rfl rfl (by
        rw [cmpStep];rfl) (Event.mk.injEq .. |>.mpr ⟨H13.pc,H13.sp,rfl,rfl⟩)
  have H14 : Ready e a 14 s14 := H13.flags _
  have rm : room a < 2^64 := by unfold room;omega
  have step14 : Fragment e s14 (if 72 ≤ room a then s14.setPC (s14.pc+12) else s14.advancePC) (quiet e 14) :=
    single ha.1 H14.mem.loaded H14.running H14.pc (by cases a.preset <;> decide)
      (.bCond .CS 12) rfl rfl rfl (by
        change (if ConditionHolds .CS (AddWithCarry64 (addr (room a)) (~~~(addr (72))) true).2 then
          s14.setPC (s14.pc+12) else s14.advancePC) = _
        simp only [ConditionHolds,subC,decide_eq_true_eq,BitVec.toNat_ofNat,Nat.mod_eq_of_lt rm,Nat.mod_eq_of_lt (by decide : 72 < 2^64)])
      (Event.mk.injEq .. |>.mpr ⟨H14.pc,H14.sp,rfl,rfl⟩)
  have rest : Runs e m a (if 72 ≤ room a then s14.setPC (s14.pc+12) else s14.advancePC)
      (if 72 ≤ room a then beginLog e a else [quiet e 15,quiet e 16]) := by
    by_cases fit : 72 ≤ room a
    · rw [ite_eq_left fit,ite_eq_left fit]
      exact beginScan he ha _ (H14.jump 12 (by decide)) x0 x1 x4 x13 x5 x9 mem ⟨work,cap,fit⟩
    · rw [ite_eq_right fit,ite_eq_right fit]
      apply finish15 ha _ H14.follow
      change Post m a 1 s9.mem.read8
      rw [mem];exact postError (fun h => fit h.2.2)
  obtain ⟨f,walk,post⟩ := rest
  exact ⟨f,step9 _ _ (step10 _ _ (step11 _ _ (step12 _ _ (step13 _ _ (step14 _ _ (walk)))))),post⟩

private theorem checkPeriod {e : Env} {a : Args} {m : Lantern.Reference.Memory}
    (he : Entry m a) (ha : admitted e m a) (s3 : State) (H3 : Ready e a 3 s3)
    (x0 : get s3 0 = addr (a.state))
    (x1 : get s3 1 = addr (a.body))
    (x4 : get s3 4 = addr (a.out))
    (mem : s3.mem.read8 = m) (work : 1048576 ≤ a.work) :
    Runs e m a s3 (boundLog e a) := by
  have hb := he.bounds
  let s4 := (put s3 13 (addr (a.state+ProcessEth1Data.field a.preset/4096*4096))).advancePC
  obtain ⟨step3,H4⟩ := logicalStep ha (s := s3) H3 13 (addr (a.state+ProcessEth1Data.field a.preset/4096*4096))
    (by decide) (by cases a.preset <;> decide) (high 13 (ProcessEth1Data.field a.preset)) rfl (by
      have eq : ∀ p, e.prog.evalInst (high 13 (ProcessEth1Data.field p)) s3 =
          (put s3 13 (get s3 0 + addr (ProcessEth1Data.field p/4096*4096))).advancePC := by
        intro p; cases p <;> simp [Program.evalInst,execInstWithSvc,evalAddSub,State.writeReg,
          State.readReg,addWithCarry64_false_res] <;> rfl
      have state : get s3 0 = addr a.state := by exact x0
      rw [eq,state,← BitVec.ofNat_add])
    (Event.mk.injEq .. |>.mpr ⟨H3.pc,H3.sp,rfl,rfl⟩) rfl rfl
  obtain ⟨step4,H5⟩ := readStep ha (s := s4) H4 5 13 272 (base a)
    (by decide) (by cases a.preset <;> decide) rfl (by
      have loc : get s4 13 = addr (a.state+ProcessEth1Data.field a.preset/4096*4096) := rfl
      rw [loc,← BitVec.ofNat_add];unfold base;cases a.preset <;> rfl)
    (by intro j hj;left;unfold Within;rw [← BitVec.ofNat_add,BitVec.toNat_ofNat,Nat.mod_eq_of_lt (by omega)];omega)
  have val4 : u64At s4.mem.read8 (base a) = a.start := by
    change u64At s3.mem.read8 _ = _
    rw [mem];exact he.startEq
  rw [val4] at step4 H5
  let s5 := (put s4 5 (addr a.start)).advancePC
  obtain ⟨step5,H6⟩ := readStep ha (s := s5) H5 9 13 280 (base a+8)
    (by decide) (by cases a.preset <;> decide) rfl (by
      have loc : get s5 13 = addr (a.state+ProcessEth1Data.field a.preset/4096*4096) := rfl
      rw [loc,← BitVec.ofNat_add];unfold base;cases a.preset <;> rfl)
    (by intro j hj;left;unfold Within;rw [← BitVec.ofNat_add,BitVec.toNat_ofNat,Nat.mod_eq_of_lt (by omega)];omega)
  have val5 : u64At s5.mem.read8 (base a+8) = a.count := by
    change u64At s3.mem.read8 _ = _
    rw [mem];exact he.countEq
  rw [val5] at step5 H6
  let s6 := (put s5 9 (addr a.count)).advancePC
  obtain ⟨step6,H7⟩ := readStep ha (s := s6) H6 6 13 296 (base a+24)
    (by decide) (by cases a.preset <;> decide) rfl (by
      have loc : get s6 13 = addr (a.state+ProcessEth1Data.field a.preset/4096*4096) := rfl
      rw [loc,← BitVec.ofNat_add];unfold base;cases a.preset <;> rfl)
    (by intro j hj;left;unfold Within;rw [← BitVec.ofNat_add,BitVec.toNat_ofNat,Nat.mod_eq_of_lt (by omega)];omega)
  have val6 : u64At s6.mem.read8 (base a+24) = a.next := by
    change u64At s3.mem.read8 _ = _
    rw [mem];exact he.nextEq
  rw [val6] at step6 H7
  let s7 := (put s6 6 (addr a.next)).advancePC
  have x9 : get s7 9 = addr a.count := rfl
  let s8 := (s7.setPState (AddWithCarry64 (addr (a.count)) (~~~(addr (bound a))) true).2).advancePC
  have step7 : Fragment e s7 s8 (quiet e 7) :=
    single ha.1 H7.mem.loaded H7.running H7.pc (by cases a.preset <;> decide)
      (.addSubImm .W64 .SUBS .xzr (r 9) (BitVec.ofNat 12 (period a.preset)) false) rfl rfl rfl (by
        have eval : ∀ p, e.prog.evalInst (.addSubImm .W64 .SUBS .xzr (r 9) (BitVec.ofNat 12 (period p)) false) s7 =
            (s7.setPState (AddWithCarry64 (get s7 9) (~~~(addr (period p))) true).2).advancePC := by
          intro p;cases p <;> rfl
        rw [eval,x9];rfl) (Event.mk.injEq .. |>.mpr ⟨H7.pc,H7.sp,rfl,rfl⟩)
  have H8 : Ready e a 8 s8 := H7.flags _
  have step8 : Fragment e s8 (if bound a ≤ a.count then s8.setPC (s8.pc+28) else s8.advancePC) (quiet e 8) :=
    single ha.1 H8.mem.loaded H8.running H8.pc (by cases a.preset <;> decide)
      (.bCond .CS 28) rfl rfl rfl (by
        change (if ConditionHolds .CS (AddWithCarry64 (addr (a.count)) (~~~(addr (bound a))) true).2 then
          s8.setPC (s8.pc+28) else s8.advancePC) = _
        simp only [ConditionHolds,subC,decide_eq_true_eq,BitVec.toNat_ofNat,
          Nat.mod_eq_of_lt (by omega : a.count < 2^64),Nat.mod_eq_of_lt (by omega : bound a < 2^64)])
      (Event.mk.injEq .. |>.mpr ⟨H8.pc,H8.sp,rfl,rfl⟩)
  have rest : Runs e m a (if bound a ≤ a.count then s8.setPC (s8.pc+28) else s8.advancePC)
      (if a.count < bound a then roomLog e a else [quiet e 15,quiet e 16]) := by
    by_cases full : bound a ≤ a.count
    · rw [ite_eq_left full,ite_eq_right (Nat.not_lt.mpr full)]
      apply finish15 ha _ (H8.jump 28 (by decide))
      change Post m a 1 s3.mem.read8
      rw [mem];exact postError (fun h => Nat.not_lt.mpr full h.2.1)
    · rw [ite_eq_right full,ite_eq_left (Nat.lt_of_not_le full)]
      apply checkRoom he ha _ H8.follow
      · exact x0
      · exact x1
      · exact x4
      · simp (config := {decide := true}) only [s8,s7,s6,s5,s4,getNext,getPS,getPutOther,getPutSame]
      · simp (config := {decide := true}) only [s8,s7,s6,s5,getNext,getPS,getPutOther,getPutSame]
      · exact x9
      · rfl
      · exact mem
      · exact work
      · exact Nat.lt_of_not_le full
  obtain ⟨f,walk,post⟩ := rest
  exact ⟨f,step3 _ _ (step4 _ _ (step5 _ _ (step6 _ _ (step7 _ _ (step8 _ _ (walk)))))),post⟩
theorem execution (e : Env) (m : Lantern.Reference.Memory) (a : Args)
    (he : Entry m a) (ha : admitted e m a) :
    Runs e m a e.state (footprint e m a) := by
  let s0 := e.state
  have H0 : Ready e a 0 s0 :=
    ⟨by simpa [s0,pcAt,ha.1.offset] using ha.2.pc,ha.2.running,
      ⟨ha.2.loaded,fun _ => rfl,fun _ h => h⟩,rfl,rfl,fun _ _ _ => rfl⟩
  have mem : s0.mem.read8 = m := funext ha.2.memory
  have x0 : get s0 0 = addr a.state := ha.2.argRegs 0 (by simp [argsList])
  have x1 : get s0 1 = addr a.body := ha.2.argRegs 1 (by simp [argsList])
  have x3 : get s0 3 = addr a.scratch := ha.2.argRegs 3 (by simp [argsList])
  have x4 : get s0 4 = addr a.out := ha.2.argRegs 4 (by simp [argsList])
  have hb := he.bounds
  obtain ⟨step0,H1⟩ := readStep ha (s := s0) H0 6 3 0 (a.scratch)
    (by decide) (by cases a.preset <;> decide) rfl (by
      have loc : get s0 3 = addr (a.scratch) := by exact x3
      rw [loc,← BitVec.ofNat_add] <;> rfl)
    (fun j hj => by rw [← BitVec.ofNat_add];exact .inr (.inr (addrIn (by unfold Fits;omega) hj)))
  have val0 : u64At s0.mem.read8 (a.scratch) = a.work := by
    change u64At s0.mem.read8 _ = _
    rw [mem];exact he.workEq
  rw [val0] at step0 H1
  let s1 := (put s0 6 (addr (a.work))).advancePC
  have x6 : get s1 6 = addr a.work := rfl
  let s2 := (s1.setPState (AddWithCarry64 (addr (a.work)) (~~~(addr (1048576))) true).2).advancePC
  have step1 : Fragment e s1 s2 (quiet e 1) :=
    single ha.1 H1.mem.loaded H1.running H1.pc (by cases a.preset <;> decide)
      (.addSubImm .W64 .SUBS .xzr (r 6) 256 true) rfl rfl rfl (by
        change (s1.setPState (AddWithCarry64 (get s1 6) (~~~(addr 1048576)) true).2).advancePC = _
        rw [x6]) (Event.mk.injEq .. |>.mpr ⟨H1.pc,H1.sp,rfl,rfl⟩)
  have H2 : Ready e a 2 s2 := H1.flags _
  have step2 : Fragment e s2 (if a.work < 1048576 then s2.setPC (s2.pc+52) else s2.advancePC) (quiet e 2) :=
    single ha.1 H2.mem.loaded H2.running H2.pc (by cases a.preset <;> decide)
      (.bCond .CC 52) rfl rfl rfl (by
        change (if ConditionHolds .CC (AddWithCarry64 (addr (a.work)) (~~~(addr (1048576))) true).2 then
          s2.setPC (s2.pc+52) else s2.advancePC) = _
        simp only [condCC,decide_eq_true_eq,BitVec.lt_def,BitVec.toNat_ofNat,
          Nat.mod_eq_of_lt (by omega : a.work < 2^64),Nat.mod_eq_of_lt (by decide : 1048576 < 2^64)])
      (Event.mk.injEq .. |>.mpr ⟨H2.pc,H2.sp,rfl,rfl⟩)
  have rest : Runs e m a (if a.work < 1048576 then s2.setPC (s2.pc+52) else s2.advancePC)
      (if 1048576 ≤ a.work then boundLog e a else [quiet e 15,quiet e 16]) := by
    by_cases fail : a.work < 1048576
    · rw [ite_eq_left fail,ite_eq_right (Nat.not_le.mpr fail)]
      apply finish15 ha _ (H2.jump 52 (by decide))
      change Post m a 1 s0.mem.read8
      rw [mem];exact postError (fun h => Nat.not_le.mpr fail h.1)
    · rw [ite_eq_right fail,ite_eq_left (Nat.le_of_not_lt fail)]
      exact checkPeriod he ha _ H2.follow x0 x1 x4 mem (Nat.le_of_not_lt fail)
  obtain ⟨f,walk,post⟩ := rest
  exact ⟨f,step0 _ _ (step1 _ _ (step2 _ _ (walk))),post⟩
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

theorem safety (e : Env) (m : Lantern.Reference.Memory) (a : Args) (he : Entry m a) :
    Safe e a (footprint e m a) (stepBound m a) := by
  have nil : Safe e a [] 0 := ⟨by simp,rfl,by simp,by simp⟩
  have b := he.bounds
  have idx (j : Nat) (hj : j < 8) : Readable a (addr a.scratch + addr j) := by
    rw [← BitVec.ofNat_add]
    exact .inr (.inr (addrIn (by unfold Fits;omega) hj))
  have rd (p : Nat) (lo : a.state ≤ p) (hi : p+8 ≤ a.state+a.extent) (j : Nat) (hj : j < 8) :
      Readable a (addr p + addr j) := by
    left;unfold Within;rw [← BitVec.ofNat_add,BitVec.toNat_ofNat,Nat.mod_eq_of_lt (by omega)];omega
  have source (i : Nat) (hi : i < 9) (j : Nat) (hj : j < 8) : Readable a (addr (src a+8*i)+addr j) := by
    right;left;unfold Within;rw [← BitVec.ofNat_add,BitVec.toNat_ofNat,Nat.mod_eq_of_lt (by omega)];omega
  have done (ok : sufficient a) : Safe e a (commitLog e a) 43 := by
    have := he.space ok
    have cnt (j : Nat) (hj : j < 8) : Writable a (addr (base a+8) + addr j) := by
      rw [← BitVec.ofNat_add];exact allowCount ok (addrIn (by unfold Fits;omega) hj)
    have data (i : Nat) (hi : i < 9) (j : Nat) (hj : j < 8) : Writable a (addr (dst a+8*i)+addr j) := by
      rw [← BitVec.ofNat_add];exact allowVote ok hi (addrIn (by unfold Fits;omega) hj)
    have result (j : Nat) (hj : j < 8) : Writable a (addr a.out+addr j) := by
      rw [← BitVec.ofNat_add];exact allowOut ok (addrIn he.outFit hj)
    have finish : Safe e a (outLog e a) 3 := (((nil.skip 103).skip 102).io 101 true (a.out) 8 result)
    have choice : Safe e a (if wins a then adoptLog e a else outLog e a) 21 := by
      split
      · next win =>
        have select (i : Nat) (hi : i < 9) (j : Nat) (hj : j < 8) : Writable a (addr (selected a+8*i)+addr j) := by
          rw [← BitVec.ofNat_add];exact allowAdopt ok win hi (addrIn (by unfold Fits;omega) hj)
        exact ((((((((((((((((((finish.io 100 true (selected a+8*8) 8 (select 8 (by decide))).io 99 false (src a+8*8) 8 (source 8 (by decide))).io 98 true (selected a+8*7) 8 (select 7 (by decide))).io 97 false (src a+8*7) 8 (source 7 (by decide))).io 96 true (selected a+8*6) 8 (select 6 (by decide))).io 95 false (src a+8*6) 8 (source 6 (by decide))).io 94 true (selected a+8*5) 8 (select 5 (by decide))).io 93 false (src a+8*5) 8 (source 5 (by decide))).io 92 true (selected a+8*4) 8 (select 4 (by decide))).io 91 false (src a+8*4) 8 (source 4 (by decide))).io 90 true (selected a+8*3) 8 (select 3 (by decide))).io 89 false (src a+8*3) 8 (source 3 (by decide))).io 88 true (selected a+8*2) 8 (select 2 (by decide))).io 87 false (src a+8*2) 8 (source 2 (by decide))).io 86 true (selected a+8*1) 8 (select 1 (by decide))).io 85 false (src a+8*1) 8 (source 1 (by decide))).io 84 true (selected a+8*0) 8 (select 0 (by decide))).io 83 false (src a+8*0) 8 (source 0 (by decide)))
      · exact finish.raise (by decide)
    exact ((((((((((((((((((((((choice.skip 82).skip 81).io 80 true (dst a+8*8) 8 (data 8 (by decide))).io 79 false (src a+8*8) 8 (source 8 (by decide))).io 78 true (dst a+8*7) 8 (data 7 (by decide))).io 77 false (src a+8*7) 8 (source 7 (by decide))).io 76 true (dst a+8*6) 8 (data 6 (by decide))).io 75 false (src a+8*6) 8 (source 6 (by decide))).io 74 true (dst a+8*5) 8 (data 5 (by decide))).io 73 false (src a+8*5) 8 (source 5 (by decide))).io 72 true (dst a+8*4) 8 (data 4 (by decide))).io 71 false (src a+8*4) 8 (source 4 (by decide))).io 70 true (dst a+8*3) 8 (data 3 (by decide))).io 69 false (src a+8*3) 8 (source 3 (by decide))).io 68 true (dst a+8*2) 8 (data 2 (by decide))).io 67 false (src a+8*2) 8 (source 2 (by decide))).io 66 true (dst a+8*1) 8 (data 1 (by decide))).io 65 false (src a+8*1) 8 (source 1 (by decide))).io 64 true (dst a+8*0) 8 (data 0 (by decide))).io 63 false (src a+8*0) 8 (source 0 (by decide))).io 62 true (base a+8) 8 cnt).skip 61)
  have cmp (i : Nat) (hi : i < a.count) (rest : List Event) (fuel : Nat)
      (after : Safe e a rest fuel) (n j : Nat) (size : j+n = 9) :
      Safe e a (compareLog e a i j rest n) (fuel+4+4*n) := by
    have bump : Safe e a (bumpLog e rest) (fuel+3) := (((after.skip 60).skip 59).skip 58)
    induction n generalizing j with
    | zero => exact bump.skip 57
    | succ n ih =>
      have hj : j < 9 := by omega
      have hr := he.rowBounds hi
      have tail : Safe e a (if word (previous a i) j = word a.vote j then compareLog e a i (j+1) rest n
          else bumpLog e rest) (fuel+4+4*n) := by
        split
        · exact ih _ (by omega)
        · exact bump.raise (by omega)
      rw [compareLog]
      exact (((((tail.skip (24+4*j)).skip (23+4*j)).io (22+4*j) false (src a+8*j) 8 (source j hj)).io
        (21+4*j) false (row a i+8*j) 8 (rd _ (by omega) (by omega))).raise (by omega))
  have scan (ok : sufficient a) (n i : Nat) (count : i+n = a.count) :
      Safe e a (scanLog e a i n) (43+40*n) := by
    induction n generalizing i with
    | zero => exact done ok
    | succ n ih =>
      rw [scanLog]
      exact (cmp i (by omega) _ _ (ih (i+1) (by omega)) 9 0 rfl).raise (by omega)
  have failed := ((nil.skip 16).skip 15)
  have ready (work : 1048576 ≤ a.work) (cap : a.count < bound a) :
      Safe e a (roomLog e a) (53+40*a.count) := by
    have path : Safe e a (if 72 ≤ room a then beginLog e a else [quiet e 15,quiet e 16])
        (47+40*a.count) := by
      split
      · next fit =>
        have go := scan ⟨work,cap,fit⟩ a.count 0 (by omega)
        exact ((((go.skip 20).skip 19).skip 18).skip 17).raise (by omega)
      · exact failed.raise (by omega)
    exact ((((((path.skip 14).skip 13).skip 12).skip 11).skip 10).skip 9).raise (by omega)
  have start (work : 1048576 ≤ a.work) : Safe e a (boundLog e a) (60+40*a.count) := by
    have path : Safe e a (if a.count < bound a then roomLog e a else [quiet e 15,quiet e 16])
        (53+40*a.count) := by
      split
      · exact ready work ‹_›
      · exact failed.raise (by omega)
    exact ((((((path.skip 8).skip 7).io 6 false (base a+24) 8 (rd (base a+24) (by omega) (by omega))).io 5 false (base a+8) 8 (rd (base a+8) (by omega) (by omega))).io 4 false (base a) 8 (rd (base a) (by omega) (by omega))).skip 3).raise (by omega)
  have path : Safe e a (if 1048576 ≤ a.work then boundLog e a else [quiet e 15,quiet e 16])
      (60+40*a.count) := by
    split
    · exact start ‹_›
    · exact failed.raise (by omega)
  exact (((path.skip 2).skip 1).io 0 false (a.scratch) 8 idx).raise (by unfold stepBound;omega)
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
  have c (i : Nat) (rest : List Event) (n j : Nat) :
      compareLog e₁ a i j rest n = compareLog e₂ a i j rest n := by
    induction n generalizing j with
    | zero => simp only [compareLog,bumpLog,quiet,pcAt,hp.1,hp.2.2.2.2.2.1]
    | succ n ih => simp only [compareLog,bumpLog,quiet,readLog,pcAt,hp.1,hp.2.2.2.2.2.1,ih]
  have scan (n i : Nat) : scanLog e₁ a i n = scanLog e₂ a i n := by
    induction n generalizing i with
    | zero => simp only [scanLog,commitLog,appendLog,selectLog,adoptLog,outLog,readLog,writeLog,quiet,pcAt,hp.1,hp.2.2.2.2.2.1]
    | succ n ih => rw [scanLog,scanLog,ih,c]
  simp only [footprint,boundLog,roomLog,beginLog,scan,quiet,readLog,pcAt,hp.1,hp.2.2.2.2.2.1]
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

abbrev ControlTrace := Lantern.Reference.ProcessEth1Data.ControlTrace machine controlExecution

theorem controlTrace : ControlTrace := by
  intro e₁ e₂ m₁ m₂ a f₁ f₂ pcs₁ pcs₂ he₁ he₂ ha₁ ha₂ hp hm ex₁ ex₂
  obtain ⟨_, hw₁, _⟩ := execution e₁ m₁ a he₁ ha₁
  obtain ⟨_, hw₂, _⟩ := execution e₂ m₂ a he₂ ha₂
  obtain ⟨t₁, hx₁, rfl⟩ := ex₁
  obtain ⟨t₂, hx₂, rfl⟩ := ex₂
  rw [(DWalk.unique hx₁ hw₁).2, (DWalk.unique hx₂ hw₂).2]
  exact congrArg (List.map Event.pc) (sameLog he₁ hp hm)
private def sampleArgs : Args := ⟨.minimal,.phase0,0x2000000,0x2010000,0x2011000,0x2012000,0x2013000,0x8000,0x200,0x8,0x4000,0x0,0x8000,Vector.replicate 9 0,#[]⟩
private def sampleBase : Lantern.Reference.Address := 0x37b040
private def sampleProg : Program := .ofWords sampleBase (words .minimal).toList
private def sampleData (p : Lantern.Reference.Address) : BitVec 8 :=
  if p = 0x2000001 then 128 else
  if p = 0x2010001 then 2 else
  if p = 0x2012000 then 8 else
  if p = 0x2001111 then 64 else
  if p = 0x2001129 then 128 else
  0
private def sampleMem : Arm64.Memory := {
  cells := fun p => if sampleBase.toNat ≤ p.toNat ∧ p.toNat < sampleBase.toNat + 416 then
    some (some Perm.rx, (sampleProg).code[(p - sampleBase).toNat]!)
    else some (some Perm.rw, sampleData p)
}
private def sampleEnv : Env := {
  state := {
    pc := sampleBase
    sp := 0x3000000
    regs := (((((RegFile.empty.write 0 (addr sampleArgs.state)).write 1 (addr sampleArgs.body)).write 2 (addr sampleArgs.config)).write 3 (addr sampleArgs.scratch)).write 4 (addr sampleArgs.out))
    mem := (sampleMem)
    status := .Running
  }
  prog := (sampleProg)
  base := sampleBase
  textBytes := 416
  calleeName := fun _ => ""
  mkEvent := event
  stackBytes := 0
  entryOffset := 0
}

private theorem sampleLoaded : (sampleProg).CodeLoaded (sampleMem) := by
  unfold Program.CodeLoaded
  refine ⟨by decide, by decide, ?_⟩
  intro i hi
  change i < 416 at hi
  have hp : (sampleBase + addr i).toNat = 0x37b040 + i := by
    rw [BitVec.toNat_add, BitVec.toNat_ofNat, show sampleBase.toNat = 0x37b040 from rfl,
      Nat.mod_eq_of_lt (by omega : i < 2 ^ 64), Nat.mod_eq_of_lt (by omega)]
  have hi' : (sampleBase + addr i - sampleBase).toNat = i := by
    rw [show sampleBase + addr i - sampleBase = addr i by bv_omega]
    rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]
  have hc : (sampleMem).cells (sampleBase + addr i) = some (some Perm.rx, (sampleProg).code[i]) := by
    simp only [sampleMem, hp, show sampleBase.toNat = 0x37b040 from rfl, hi']
    rw [ite_eq_left (by omega : 0x37b040 ≤ 0x37b040 + i ∧ 0x37b040 + i < 0x37b040 + 416),
      getElem!_pos (sampleProg).code i hi]
  change (sampleMem).read8 (sampleBase + addr i) = _ ∧ (sampleMem).perm (sampleBase + addr i) = some Perm.rx ∧
    (sampleMem).isLazyFree (sampleBase + addr i) = false
  simp [Arm64.Memory.read8, Arm64.Memory.perm, Arm64.Memory.isLazyFree, hc] <;> exact ⟨rfl, rfl⟩

private theorem samplePerm (q : Lantern.Reference.Address) (hq : 0x37b040 + 416 ≤ q.toNat) :
    (sampleMem).canRead q 1 = true ∧ (sampleMem).canWrite q 1 = true := by
  have hc : (sampleMem).cells q = some (some Perm.rw, sampleData q) := by
    change (if 0x37b040 ≤ q.toNat ∧ q.toNat < 0x37b040 + 416 then _ else _) = _
    rw [ite_eq_right (by omega : ¬(0x37b040 ≤ q.toNat ∧ q.toNat < 0x37b040 + 416))]
  simp only [Arm64.Memory.canRead, Arm64.Memory.canWrite, Arm64.Memory.allPerm, Arm64.Memory.allNoLazyFree,
    Arm64.Memory.perm, Arm64.Memory.isLazyFree, hc]
  exact ⟨rfl, rfl⟩

theorem nonVacuity : ∃ e m a, contract.entry m a ∧ (machine).admissible e m a := by
  have ent : Entry (sampleMem).read8 sampleArgs := by
    constructor
    all_goals first
      | (unfold Fits; decide)
      | (unfold Apart; decide)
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
      | 0 | 1 | 2 | 3 | 4 => rfl
      | _ + 5 => change _ < 5 at hi; omega
    · intro q hq
      change 0x3000000 - 0 ≤ q.toNat ∧ q.toNat < 0x3000000 at hq
      omega
    · intro q hq h
      change Writable sampleArgs q at hq
      have hw := ent.written hq
      change Within 0x2000000 0x8000 q ∨ Within 0x2013000 8 q at hw
      unfold Within at hw
      change 0x37b040 ≤ q.toNat ∧ q.toNat < 0x37b040 + 416 at h
      omega
    · intro q hq
      change 0x3000000 - 0 ≤ q.toNat ∧ q.toNat < 0x3000000 at hq
      omega
    · intro q hq
      change Within 0x2000000 0x8000 q ∨ Within 0x2010000 512 q ∨ Within 0x2012000 8 q at hq
      unfold Within at hq
      exact ((samplePerm) q (by omega)).1
    · intro q hq
      change Writable sampleArgs q at hq
      have hw := ent.written hq
      change Within 0x2000000 0x8000 q ∨ Within 0x2013000 8 q at hw
      unfold Within at hw
      exact (samplePerm) q (by omega)

end Lantern.Proofs.ARM64.lantern_process_eth1_data

namespace Lantern.ARM64.lantern_process_eth1_data

abbrev machine := Lantern.Proofs.ARM64.lantern_process_eth1_data.machine
abbrev stepBound := Lantern.Proofs.ARM64.lantern_process_eth1_data.stepBound

theorem equal : Lantern.Reference.ProcessEth1Data.spec.Equal .arm64 stepBound machine :=
  Lantern.Proofs.ARM64.lantern_process_eth1_data.equal

theorem publicTrace : Lantern.Reference.ProcessEth1Data.spec.PublicTrace machine :=
  Lantern.Proofs.ARM64.lantern_process_eth1_data.publicTrace

theorem nonVacuity : ∃ e m a, Lantern.Reference.ProcessEth1Data.spec.entry m a ∧ machine.admissible e m a :=
  Lantern.Proofs.ARM64.lantern_process_eth1_data.nonVacuity

theorem controlTrace : Lantern.Proofs.ARM64.lantern_process_eth1_data.ControlTrace :=
  Lantern.Proofs.ARM64.lantern_process_eth1_data.controlTrace

end Lantern.ARM64.lantern_process_eth1_data
