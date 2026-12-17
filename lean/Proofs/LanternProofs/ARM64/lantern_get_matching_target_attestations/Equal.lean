import LanternProofs.ARM64.lantern_seen_size.TailOps
import LanternProofs.ARM64.lantern_store_size.Execution
import LanternReference.GetMaxPayloadGasLimit
import LanternProofs.MatchingTargetArithmetic
import LanternModels.ARM64.lantern_get_matching_target_attestationsImage
import LanternProofs.ARM64.lantern_app_store_slot.Loop

namespace Lantern.Proofs.ARM64.lantern_get_matching_target_attestations

open Arm64 Lantern.Contract Lantern.Models Lantern.Models.ARM64
open Lantern.Reference Lantern.Reference.GetMatchingTargetAttestations
open Lantern.Proofs.ARM64.Contract Lantern.Proofs.ARM64.Helpers Lantern.Proofs.ARM64.Helpers.Mem
open Lantern.Proofs.ARM64.lantern_app_store_slot
  (r get put load movZ regOp retInst event loadStep movZStep immOp subResult cmpStep subC subZ addRegStep subRegStep retStep
    getPutSame getPutOther getNext getPc pcAt advancePcAt pcForward)

set_option linter.unusedSimpArgs false
set_option maxHeartbeats 1500000
set_option maxRecDepth 6144

private abbrev contract := spec

abbrev stepBound (_ : Lantern.Reference.Memory) (a : Args) := 50+32*a.count

def words (p : Shape) := match p with
  | .mainnet => lantern_get_matching_target_attestations.words0
  | .minimal => lantern_get_matching_target_attestations.words1

def lengthOf (_ : Shape) := 71

private abbrev field (dst base : Nat) (off : BitVec 64) : Instr :=
  .ldr .W64 .X64 false (r dst) (.Offset (r base) off)

private abbrev publish (src : Reg) (base : Nat) (off : BitVec 64) : Instr :=
  .str .X64 src (.Offset (r base) off)
private abbrev high (dst n : Nat) : Instr :=
  .addSubImm .W64 .ADD (r dst) (r 0) (BitVec.ofNat 12 (n/4096)) true


def instruction (p : Shape) : Nat → Instr
  | 0 => field 3 0 48
  | 1 => .bitfield .W64 .UBFM (r 3) (r 3) (log2SlotsPerEpoch p) 63
  | 2 => field 6 1 0
  | 3 => high 4 (curRef p)
  | 4 => immOp .ADD 4 4 (BitVec.ofNat 12 (curRef p%4096))
  | 5 => regOp .SUBS .xzr (r 6) (r 3)
  | 6 => .bCond .EQ 24
  | 7 => .bCond .HI 240
  | 8 => immOp .SUB 3 3 1
  | 9 => regOp .SUBS .xzr (r 6) (r 3)
  | 10 => .bCond .NE 228
  | 11 => immOp .SUB 4 4 16
  | 12 => field 5 4 8
  | 13 => movZ 11 24
  | 14 => .addSubShift .W64 .ADD (r 12) (r 11) (r 5) .LSL 3
  | 15 => field 7 2 0
  | 16 => regOp .SUBS .xzr (r 7) (r 12)
  | 17 => .bCond .CC 208
  | 18 => movZ 10 0
  | 19 => .cbz .W64 false (r 5) 160
  | 20 => .bitfield .W64 .UBFM (r 6) (r 6) (64-log2SlotsPerEpoch p) (63-log2SlotsPerEpoch p)
  | 21 => field 7 0 48
  | 22 => regOp .SUBS .xzr (r 6) (r 7)
  | 23 => .bCond .CS 160
  | 24 => movZ 12 (BitVec.ofNat 16 (slotsPerHistoricalRoot p))
  | 25 => regOp .ADD (r 13) (r 6) (r 12)
  | 26 => regOp .SUBS .xzr (r 13) (r 6)
  | 27 => .bCond .CC 152
  | 28 => .logicalImm .W64 .AND (r 6) (r 6) (addr (slotsPerHistoricalRoot p-1))
  | 29 => immOp .ADD 12 0 184
  | 30 => .addSubShift .W64 .ADD (r 12) (r 12) (r 6) .LSL 5
  | 31 => field 8 4 0
  | 32 => movZ 9 0
  | 33 => regOp .SUBS .xzr (r 9) (r 5)
  | 34 => .bCond .CS 100
  | 35 => regOp .ADD (r 7) (r 0) (r 8)
  | 36 => field 13 7 120
  | 37 => field 14 12 0
  | 38 => regOp .SUBS .xzr (r 13) (r 14)
  | 39 => .bCond .NE 64
  | 40 => field 13 7 128
  | 41 => field 14 12 8
  | 42 => regOp .SUBS .xzr (r 13) (r 14)
  | 43 => .bCond .NE 48
  | 44 => field 13 7 136
  | 45 => field 14 12 16
  | 46 => regOp .SUBS .xzr (r 13) (r 14)
  | 47 => .bCond .NE 32
  | 48 => field 13 7 144
  | 49 => field 14 12 24
  | 50 => regOp .SUBS .xzr (r 13) (r 14)
  | 51 => .bCond .NE 16
  | 52 => .addSubShift .W64 .ADD (r 6) (r 2) (r 10) .LSL 3
  | 53 => publish (r 8) 6 24
  | 54 => immOp .ADD 10 10 1
  | 55 => field 6 7 0
  | 56 => regOp .ADD (r 8) (r 8) (r 6)
  | 57 => immOp .ADD 9 9 1
  | 58 => .b (-100)
  | 59 => publish (r 11) 2 8
  | 60 => publish (r 10) 2 16
  | 61 => movZ 0 0
  | 62 => retInst
  | 63 => movZ 0 2
  | 64 => retInst
  | 65 => movZ 0 4
  | 66 => retInst
  | 67 => movZ 0 3
  | 68 => retInst
  | 69 => movZ 0 1
  | 70 => retInst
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



private theorem finish61 {e : Env} {a : Args} {m : Lantern.Reference.Memory}
    (ha : admitted e m a) (b : State) (h : Ready e a 61 b)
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
  have fetched := fetch (s := d) (i := ⟨62,by unfold lengthOf;decide⟩) ha.1 loaded pd
  rw [show instruction (shape a) 62 = retInst by rfl] at fetched
  have done := DWalk.last (s := d) (prog := e.prog) (mkEv := e.mkEvent) h.running
    fetched (by rfl) (by rw [last]; exact h.running)
  have obs : e.mkEvent retInst d = quiet e 62 := by
    rw [ha.1.mkEvent]
    exact Event.mk.injEq .. |>.mpr ⟨pd,h.sp,rfl,rfl⟩
  rw [last,obs] at done

  have third : Fragment e b d (quiet e 61) :=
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



private theorem finish63 {e : Env} {a : Args} {m : Lantern.Reference.Memory}
    (ha : admitted e m a) (b : State) (h : Ready e a 63 b)
    (ok : Post m a 2 b.mem.read8) : Runs e m a b [quiet e 63, quiet e 64] := by
  have pc := h.pc
  have loaded : e.prog.CodeLoaded b.mem := h.mem.loaded
  let d := (put b 0 2).advancePC
  let f := d.setPC (ret e)
  have pd : d.pc = pcAt e 64 := advancePcAt (s := put b 0 2) pc
  have saved (k : Nat) (lo : 18 ≤ k) (up : k ≤ 30) : get d k = get e.state k := by
    have same : get b k = get b k := rfl
    simp only [d,getNext,getPutOther _ _ _ _ (apartReg lo up (by decide : 0 < 18)),same]
    exact h.saved k lo up
  have last : e.prog.evalInst retInst d = f := by
    rw [retStep,saved 30 (by decide) (by decide)]
    rfl
  have fetched := fetch (s := d) (i := ⟨64,by unfold lengthOf;decide⟩) ha.1 loaded pd
  rw [show instruction (shape a) 64 = retInst by rfl] at fetched
  have done := DWalk.last (s := d) (prog := e.prog) (mkEv := e.mkEvent) h.running
    fetched (by rfl) (by rw [last]; exact h.running)
  have obs : e.mkEvent retInst d = quiet e 64 := by
    rw [ha.1.mkEvent]
    exact Event.mk.injEq .. |>.mpr ⟨pd,h.sp,rfl,rfl⟩
  rw [last,obs] at done

  have third : Fragment e b d (quiet e 63) :=
    single ha.1 loaded h.running pc (by unfold lengthOf;decide) (movZ 0 2)
      (by rfl) rfl rfl
      (movZStep e.prog b 0 2) (Event.mk.injEq .. |>.mpr ⟨pc,h.sp,rfl,rfl⟩)
  refine ⟨f,third _ _ done,⟨⟨⟨rfl,h.sp,?_,?_⟩,h.fp⟩,h.running,?_,?_⟩,?_⟩
  · intro j lo up
    exact saved j (by omega) (by omega)
  · exact saved 18 (by decide) (by decide)
  · exact h.mem.perm
  · exact h.mem.lazyOk
  · simp only [f,d,getPc,getNext,getPutSame _ 0 _ (by decide)]
    exact ok



private theorem finish65 {e : Env} {a : Args} {m : Lantern.Reference.Memory}
    (ha : admitted e m a) (b : State) (h : Ready e a 65 b)
    (ok : Post m a 4 b.mem.read8) : Runs e m a b [quiet e 65, quiet e 66] := by
  have pc := h.pc
  have loaded : e.prog.CodeLoaded b.mem := h.mem.loaded
  let d := (put b 0 4).advancePC
  let f := d.setPC (ret e)
  have pd : d.pc = pcAt e 66 := advancePcAt (s := put b 0 4) pc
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



private theorem finish67 {e : Env} {a : Args} {m : Lantern.Reference.Memory}
    (ha : admitted e m a) (b : State) (h : Ready e a 67 b)
    (ok : Post m a 3 b.mem.read8) : Runs e m a b [quiet e 67, quiet e 68] := by
  have pc := h.pc
  have loaded : e.prog.CodeLoaded b.mem := h.mem.loaded
  let d := (put b 0 3).advancePC
  let f := d.setPC (ret e)
  have pd : d.pc = pcAt e 68 := advancePcAt (s := put b 0 3) pc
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
    single ha.1 loaded h.running pc (by unfold lengthOf;decide) (movZ 0 3)
      (by rfl) rfl rfl
      (movZStep e.prog b 0 3) (Event.mk.injEq .. |>.mpr ⟨pc,h.sp,rfl,rfl⟩)
  refine ⟨f,third _ _ done,⟨⟨⟨rfl,h.sp,?_,?_⟩,h.fp⟩,h.running,?_,?_⟩,?_⟩
  · intro j lo up
    exact saved j (by omega) (by omega)
  · exact saved 18 (by decide) (by decide)
  · exact h.mem.perm
  · exact h.mem.lazyOk
  · simp only [f,d,getPc,getNext,getPutSame _ 0 _ (by decide)]
    exact ok



private theorem finish69 {e : Env} {a : Args} {m : Lantern.Reference.Memory}
    (ha : admitted e m a) (b : State) (h : Ready e a 69 b)
    (ok : Post m a 1 b.mem.read8) : Runs e m a b [quiet e 69, quiet e 70] := by
  have pc := h.pc
  have loaded : e.prog.CodeLoaded b.mem := h.mem.loaded
  let d := (put b 0 1).advancePC
  let f := d.setPC (ret e)
  have pd : d.pc = pcAt e 70 := advancePcAt (s := put b 0 1) pc
  have saved (k : Nat) (lo : 18 ≤ k) (up : k ≤ 30) : get d k = get e.state k := by
    have same : get b k = get b k := rfl
    simp only [d,getNext,getPutOther _ _ _ _ (apartReg lo up (by decide : 0 < 18)),same]
    exact h.saved k lo up
  have last : e.prog.evalInst retInst d = f := by
    rw [retStep,saved 30 (by decide) (by decide)]
    rfl
  have fetched := fetch (s := d) (i := ⟨70,by unfold lengthOf;decide⟩) ha.1 loaded pd
  rw [show instruction (shape a) 70 = retInst by rfl] at fetched
  have done := DWalk.last (s := d) (prog := e.prog) (mkEv := e.mkEvent) h.running
    fetched (by rfl) (by rw [last]; exact h.running)
  have obs : e.mkEvent retInst d = quiet e 70 := by
    rw [ha.1.mkEvent]
    exact Event.mk.injEq .. |>.mpr ⟨pd,h.sp,rfl,rfl⟩
  rw [last,obs] at done

  have third : Fragment e b d (quiet e 69) :=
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



private theorem scaled (x n : Nat) (hn : n < 2^64) :
    addr x + (addr n <<< 3) = addr (x+8*n) := by
  have h : addr n <<< 3 = addr (n*8) := by
    apply BitVec.eq_of_toNat_eq
    rw [BitVec.toNat_shiftLeft,BitVec.toNat_ofNat,Nat.mod_eq_of_lt hn,Nat.shiftLeft_eq];rfl
  rw [h,← BitVec.ofNat_add,Nat.mul_comm 8]






def endLog (e : Env) (a : Args) := writeLog e 59 (a.out+8) :: writeLog e 60 (a.out+16) :: quiet e 61 :: quiet e 62 :: []
def advanceLog (e : Env) (a : Args) (i : Nat) (tail : List Event) :=
  readLog e 55 (cursor a i) :: quiet e 56 :: quiet e 57 :: quiet e 58 :: tail
def putLog (e : Env) (m : Lantern.Reference.Memory) (a : Args) (i : Nat) (tail : List Event) :=
  quiet e 52 :: writeLog e 53 (cell a (used m a i)) :: quiet e 54 :: advanceLog e a i tail
def test3Log (e : Env) (m : Lantern.Reference.Memory) (a : Args) (i : Nat) (tail : List Event) :=
  readLog e 48 (cursor a i+144) :: readLog e 49 (rootAt a+24) :: quiet e 50 :: quiet e 51 :: (if left m a i 24 = right m a 24 then putLog e m a i tail else advanceLog e a i tail)
def test2Log (e : Env) (m : Lantern.Reference.Memory) (a : Args) (i : Nat) (tail : List Event) :=
  readLog e 44 (cursor a i+136) :: readLog e 45 (rootAt a+16) :: quiet e 46 :: quiet e 47 :: (if left m a i 16 = right m a 16 then test3Log e m a i tail else advanceLog e a i tail)
def test1Log (e : Env) (m : Lantern.Reference.Memory) (a : Args) (i : Nat) (tail : List Event) :=
  readLog e 40 (cursor a i+128) :: readLog e 41 (rootAt a+8) :: quiet e 42 :: quiet e 43 :: (if left m a i 8 = right m a 8 then test2Log e m a i tail else advanceLog e a i tail)
def test0Log (e : Env) (m : Lantern.Reference.Memory) (a : Args) (i : Nat) (tail : List Event) :=
  readLog e 36 (cursor a i+120) :: readLog e 37 (rootAt a+0) :: quiet e 38 :: quiet e 39 :: (if left m a i 0 = right m a 0 then test1Log e m a i tail else advanceLog e a i tail)
def loopLog (e : Env) (m : Lantern.Reference.Memory) (a : Args) (i : Nat) : Nat → List Event
  | 0 => quiet e 33 :: quiet e 34 :: endLog e a
  | n+1 => quiet e 33 :: quiet e 34 :: quiet e 35 :: test0Log e m a i (loopLog e m a (i+1) n)
def lookupLog (e : Env) (m : Lantern.Reference.Memory) (a : Args) :=
  quiet e 20 :: readLog e 21 (a.state+48) :: quiet e 22 :: quiet e 23 :: (if first a < a.slot.toNat then
    quiet e 24 :: quiet e 25 :: quiet e 26 :: quiet e 27 :: (if first a+hist a < 2^64 then quiet e 28 :: quiet e 29 :: quiet e 30 :: readLog e 31 (headAt a) :: quiet e 32 :: loopLog e m a 0 a.count
      else quiet e 65 :: quiet e 66 :: []) else quiet e 63 :: quiet e 64 :: [])
def selectedLog (e : Env) (m : Lantern.Reference.Memory) (a : Args) :=
  readLog e 12 (headAt a+8) :: quiet e 13 :: quiet e 14 :: readLog e 15 (a.out) :: quiet e 16 :: quiet e 17 :: (if a.room < need a then quiet e 69 :: quiet e 70 :: [] else
    quiet e 18 :: quiet e 19 :: (if a.count = 0 then endLog e a else lookupLog e m a))
def invalidLog (e : Env) := quiet e 67 :: quiet e 68 :: []
def olderLog (e : Env) (m : Lantern.Reference.Memory) (a : Args) :=
  quiet e 7 :: (if current a < a.query.toNat then invalidLog e else
    quiet e 8 :: quiet e 9 :: quiet e 10 :: (if a.query.toNat = prev a then quiet e 11 :: selectedLog e m a else invalidLog e))
def footprint (e : Env) (m : Lantern.Reference.Memory) (a : Args) :=
  readLog e 0 (a.state+48) :: quiet e 1 :: readLog e 2 (a.epoch) :: quiet e 3 :: quiet e 4 :: quiet e 5 :: quiet e 6 :: (if a.query.toNat = current a then selectedLog e m a else olderLog e m a)

private structure Loop (m : Lantern.Reference.Memory) (a : Args) (i : Nat) (s : State) : Prop where
  src : get s 0 = addr a.state
  dst : get s 2 = addr a.out
  num : get s 5 = addr a.count
  cur : get s 8 = addr (pos a i)
  idx : get s 9 = addr i
  len : get s 10 = addr (used m a i)
  fixed : get s 11 = addr 24
  root : get s 12 = addr (rootAt a)

private theorem publishList {e : Env} {a : Args} {m : Lantern.Reference.Memory}
    (he : Entry m a) (ha : admitted e m a) (ok : Recent a) (cap : need a ≤ a.room) (good : Good a)
    (s59 : State) (H59 : Ready e a 59 s59) (h : Scanned m a a.count s59.mem.read8)
    (dst : get s59 2 = addr a.out) (fixed : get s59 11 = addr 24)
    (len : get s59 10 = addr (used m a a.count)) :
    Runs e m a s59 (endLog e a) := by
  have hb := he.bounds
  have hn := he.num
  have hu := usedBound m a a.count
  have room : 24+8*a.count ≤ a.room := cap
  obtain ⟨s60,step59,H60,off,keep⟩ := storeNext ha (s := s59) H59 (r 11) 2 8 (a.out+8)
    24 (by unfold lengthOf;decide) rfl (by rw [dst,← BitVec.ofNat_add]) fixed (by decide)
    (by unfold Fits;omega) (by intro q h;refine ⟨⟨ok,cap,good⟩,?_⟩;unfold Within at *;omega)
  obtain ⟨s61,step60,H61,num,_⟩ := storeNext ha (s := s60) H60 (r 10) 2 16 (a.out+16)
    (used m a a.count) (by unfold lengthOf;decide) rfl (by rw [keep,dst,← BitVec.ofNat_add]) ((keep 10).trans len)
    (by omega) (by unfold Fits;omega) (by intro q h;refine ⟨⟨ok,cap,good⟩,?_⟩;unfold Within at *;omega)
  have rest := finish61 ha _ H61 (h.finish he ok cap good off num)
  obtain ⟨f,walk,post⟩ := rest
  exact ⟨f,step59 _ _ (step60 _ _ (walk)),post⟩

private theorem advance {e : Env} {a : Args} {m : Lantern.Reference.Memory}
    (he : Entry m a) (ha : admitted e m a) (_ok : Recent a) (cap : need a ≤ a.room) (_good : Good a)
    {i : Nat} (hi : i < a.count) {tail : List Event}
    (cont : ∀ s, Ready e a 33 s → Loop m a (i+1) s → Scanned m a (i+1) s.mem.read8 → Runs e m a s tail)
    (s55 : State) (H55 : Ready e a 55 s55) (src : get s55 0 = addr a.state) (dst : get s55 2 = addr a.out) (num : get s55 5 = addr a.count)
    (cur : get s55 8 = addr (pos a i)) (idx : get s55 9 = addr i) (fixed : get s55 11 = addr 24)
    (root : get s55 12 = addr (rootAt a))
    (ptr : get s55 7 = addr (cursor a i)) (h : Scanned m a (i+1) s55.mem.read8) (len : get s55 10 = addr (used m a (i+1))) :
    Runs e m a s55 (advanceLog e a i tail) := by
  have hb := he.bounds
  have hc := he.range hi
  have hr := rootRange he
  have hn := he.num
  have hu := usedBound m a i
  have room : a.out+24+8*a.count ≤ 2^64 := by unfold need at cap;omega
  obtain ⟨step55,H56⟩ := readStep ha (s := s55) H55 6 7 0 (cursor a i)
    (by decide) (by unfold lengthOf;decide) rfl (by rw [ptr,← BitVec.ofNat_add,Nat.add_zero]) (fun j hj => (by left;rw [← BitVec.ofNat_add];unfold Within;rw [BitVec.toNat_ofNat,Nat.mod_eq_of_lt (by omega)];omega))
  have val55 : u64At s55.mem.read8 (cursor a i) = u64At m (cursor a i) := by
    exact h.next he cap hi
  rw [val55] at step55 H56
  let s56 := (put s55 6 (addr (u64At m (cursor a i)))).advancePC
  let s57 := (put s56 8 (addr (pos a (i+1)))).advancePC
  obtain ⟨step56,H57⟩ := logicalStep ha (s := s56) H56 8 (addr (pos a (i+1)))
    (by decide) (by unfold lengthOf;decide) (regOp .ADD (r 8) (r 8) (r 6)) rfl (by
      rw [addRegStep,show get s56 8 = addr (pos a i) from cur,
        show get s56 6 = addr (u64At m (cursor a i)) from rfl,← BitVec.ofNat_add,hc.2.2])
    (Event.mk.injEq .. |>.mpr ⟨H56.pc,H56.sp,rfl,rfl⟩) rfl rfl
  let s58 := (put s57 9 (addr (i+1))).advancePC
  obtain ⟨step57,H58⟩ := logicalStep ha (s := s57) H57 9 (addr (i+1))
    (by decide) (by unfold lengthOf;decide) (immOp .ADD 9 9 1) rfl (by
      change (put s57 9 (AddWithCarry64 (get s57 9) 1 false).1).advancePC = _
      rw [addWithCarry64_false_res,show get s57 9 = addr (i) from idx]
      change (put s57 9 (addr (i) + addr 1)).advancePC = _
      rw [← BitVec.ofNat_add])
    (Event.mk.injEq .. |>.mpr ⟨H57.pc,H57.sp,rfl,rfl⟩) rfl rfl
  have step58 : Fragment e s58 (s58.setPC (s58.pc+(-100))) (quiet e 58) :=
    single ha.1 H58.mem.loaded H58.running H58.pc (by unfold lengthOf;decide)
      (.b (-100)) rfl rfl rfl (by
        rfl) (Event.mk.injEq .. |>.mpr ⟨H58.pc,H58.sp,rfl,rfl⟩)
  have rest := cont _ (H58.jump (-100) (by decide))
    ⟨src,dst,num,rfl,rfl,len,fixed,root⟩ h
  obtain ⟨f,walk,post⟩ := rest
  exact ⟨f,step55 _ _ (step56 _ _ (step57 _ _ (step58 _ _ (walk)))),post⟩

private theorem pushIndex {e : Env} {a : Args} {m : Lantern.Reference.Memory}
    (he : Entry m a) (ha : admitted e m a) (ok : Recent a) (cap : need a ≤ a.room) (good : Good a)
    {i : Nat} (hi : i < a.count) {tail : List Event}
    (cont : ∀ s, Ready e a 33 s → Loop m a (i+1) s → Scanned m a (i+1) s.mem.read8 → Runs e m a s tail)
    (s52 : State) (H52 : Ready e a 52 s52) (u : Loop m a i s52)
    (ptr : get s52 7 = addr (cursor a i)) (h : Scanned m a i s52.mem.read8) (yes : selected m a i = true) :
    Runs e m a s52 (putLog e m a i tail) := by
  have hb := he.bounds
  have hc := he.range hi
  have hr := rootRange he
  have hn := he.num
  have hu := usedBound m a i
  have room : a.out+24+8*a.count ≤ 2^64 := by unfold need at cap;omega
  let s53 := (put s52 6 (addr (a.out+8*(used m a i)))).advancePC
  obtain ⟨step52,H53⟩ := logicalStep ha (s := s52) H52 6 (addr (a.out+8*(used m a i)))
    (by decide) (by unfold lengthOf;decide) (.addSubShift .W64 .ADD (r 6) (r 2) (r 10) .LSL 3) rfl (by
      have effect : e.prog.evalInst (.addSubShift .W64 .ADD (r 6) (r 2) (r 10) .LSL 3) s52 =
          (put s52 6 (get s52 2 + (get s52 10 <<< 3))).advancePC := by
        simp [Program.evalInst,execInstWithSvc,evalAddSub,State.writeReg,State.readReg,addWithCarry64_false_res] <;> rfl
      rw [effect,show get s52 2 = addr (a.out) from u.dst,show get s52 10 = addr (used m a i) from u.len,scaled _ _ (by omega)])
    (Event.mk.injEq .. |>.mpr ⟨H52.pc,H52.sp,rfl,rfl⟩) rfl rfl
  obtain ⟨s54,step53,H54,wr,keep⟩ := storeNext ha (s := s53) H53 (r 8) 6 24 (cell a (used m a i))
    (pos a i) (by unfold lengthOf;decide) rfl
    (by change addr (a.out+8*used m a i) + addr 24 = _;rw [← BitVec.ofNat_add];unfold cell;congr 1;omega)
    u.cur (by unfold cursor at hc;omega) (by unfold Fits cell;omega)
    (fun _ hq => writableCell (m := m) ok good cap hi hq)
  let s55 := (put s54 10 (addr (used m a i+1))).advancePC
  obtain ⟨step54,H55⟩ := logicalStep ha (s := s54) H54 10 (addr (used m a i+1))
    (by decide) (by unfold lengthOf;decide) (immOp .ADD 10 10 1) rfl (by
      change (put s54 10 (AddWithCarry64 (get s54 10) 1 false).1).advancePC = _
      rw [addWithCarry64_false_res,show get s54 10 = addr (used m a i) from (keep 10).trans u.len]
      change (put s54 10 (addr (used m a i) + addr 1)).advancePC = _
      rw [← BitVec.ofNat_add])
    (Event.mk.injEq .. |>.mpr ⟨H54.pc,H54.sp,rfl,rfl⟩) rfl rfl
  have rest := advance he ha ok cap good hi cont _ H55
    ((keep 0).trans u.src) ((keep 2).trans u.dst) ((keep 5).trans u.num) ((keep 8).trans u.cur)
    ((keep 9).trans u.idx) ((keep 11).trans u.fixed) ((keep 12).trans u.root) ((keep 7).trans ptr)
    (h.push he cap hi yes wr) (by rw [usedNext yes];rfl)
  obtain ⟨f,walk,post⟩ := rest
  exact ⟨f,step52 _ _ (step53 _ _ (step54 _ _ (walk))),post⟩
private theorem condHI (x y : BitVec 64) :
    ConditionHolds .HI (AddWithCarry64 x (~~~y) true).2 = decide (y.toNat < x.toNat) := by
  simp only [ConditionHolds,subC,subZ]
  apply Bool.eq_iff_iff.mpr
  simp only [Bool.and_eq_true,Bool.not_eq_true',decide_eq_true_eq,beq_eq_false_iff_ne]
  bv_omega

private theorem condNE (x y : BitVec 64) :
    ConditionHolds .NE (AddWithCarry64 x (~~~y) true).2 = decide (x ≠ y) := by
  simp only [ConditionHolds,subZ]
  apply Bool.eq_iff_iff.mpr
  simp only [Bool.not_eq_true',decide_eq_true_eq,beq_eq_false_iff_ne]
  bv_omega



private theorem compare3 {e : Env} {a : Args} {m : Lantern.Reference.Memory}
    (he : Entry m a) (ha : admitted e m a) (ok : Recent a) (cap : need a ≤ a.room) (good : Good a)
    {i : Nat} (hi : i < a.count) {tail : List Event}
    (cont : ∀ s, Ready e a 33 s → Loop m a (i+1) s → Scanned m a (i+1) s.mem.read8 → Runs e m a s tail)
    (s48 : State) (H48 : Ready e a 48 s48) (u : Loop m a i s48)
    (ptr : get s48 7 = addr (cursor a i)) (h : Scanned m a i s48.mem.read8) (p0 : left m a i 0 = right m a 0) (p1 : left m a i 8 = right m a 8) (p2 : left m a i 16 = right m a 16) :
    Runs e m a s48 (test3Log e m a i tail) := by
  have hb := he.bounds
  have hc := he.range hi
  have hr := rootRange he
  have hn := he.num
  have hu := usedBound m a i
  have room : a.out+24+8*a.count ≤ 2^64 := by unfold need at cap;omega
  obtain ⟨step48,H49⟩ := readStep ha (s := s48) H48 13 7 144 (cursor a i+144)
    (by decide) (by unfold lengthOf;decide) rfl (by rw [ptr,← BitVec.ofNat_add]) (fun j hj => (by left;rw [← BitVec.ofNat_add];unfold Within;rw [BitVec.toNat_ofNat,Nat.mod_eq_of_lt (by omega)];omega))
  have val48 : u64At s48.mem.read8 (cursor a i+144) = left m a i 24 := by
    exact (h.fields he cap hi 24 (by decide)).1
  rw [val48] at step48 H49
  let s49 := (put s48 13 (addr (left m a i 24))).advancePC
  obtain ⟨step49,H50⟩ := readStep ha (s := s49) H49 14 12 24 (rootAt a+24)
    (by decide) (by unfold lengthOf;decide) rfl (by have r12 : get s49 12 = addr (rootAt a) := u.root;rw [r12,← BitVec.ofNat_add]) (fun j hj => (by left;rw [← BitVec.ofNat_add];unfold Within;rw [BitVec.toNat_ofNat,Nat.mod_eq_of_lt (by omega)];omega))
  have val49 : u64At s49.mem.read8 (rootAt a+24) = right m a 24 := by
    exact (h.fields he cap hi 24 (by decide)).2
  rw [val49] at step49 H50
  let s50 := (put s49 14 (addr (right m a 24))).advancePC
  let flags50 := (AddWithCarry64 (addr (left m a i 24)) (~~~(addr (right m a 24))) true).2
  let s51 := (s50.setPState flags50).advancePC
  have step50 : Fragment e s50 (s51) (quiet e 50) :=
    single ha.1 H50.mem.loaded H50.running H50.pc (by unfold lengthOf;decide)
      (regOp .SUBS .xzr (r 13) (r 14)) rfl rfl rfl (by
        rw [cmpStep,show get s50 13 = addr (left m a i 24) from rfl,show get s50 14 = addr (right m a 24) from rfl] <;> rfl) (Event.mk.injEq .. |>.mpr ⟨H50.pc,H50.sp,rfl,rfl⟩)
  have H51 := H50.flags flags50
  have step51 : Fragment e s51 (if left m a i 24 = right m a 24 then s51.advancePC else s51.setPC (s51.pc+16)) (quiet e 51) :=
    single ha.1 H51.mem.loaded H51.running H51.pc (by unfold lengthOf;decide)
      (.bCond .NE 16) rfl rfl rfl (by
        change (if ConditionHolds .NE flags50 then s51.setPC (s51.pc+16) else s51.advancePC) = _
        simp only [flags50,condNE,decide_eq_true_eq,ne_eq,natEq _ _
          (show left m a i 24 < 2^64 from u64At_lt ..)
          (show right m a 24 < 2^64 from u64At_lt ..),ite_not]) (Event.mk.injEq .. |>.mpr ⟨H51.pc,H51.sp,rfl,rfl⟩)
  have rest : Runs e m a (if left m a i 24 = right m a 24 then s51.advancePC else s51.setPC (s51.pc+16)) (if left m a i 24 = right m a 24 then putLog e m a i tail else advanceLog e a i tail) := by
    by_cases p3 : left m a i 24 = right m a 24
    · simp only [ite_eq_left p3]
      exact pushIndex he ha ok cap good hi cont _ H51.follow ⟨u.src,u.dst,u.num,u.cur,u.idx,u.len,u.fixed,u.root⟩ ptr h (by unfold selected;exact decide_eq_true ⟨p0,p1,p2,p3⟩)
    · simp only [ite_eq_right p3]
      have skip : selected m a i = false := by
        unfold selected
        exact decide_eq_false (fun eq => p3 eq.2.2.2)
      exact advance he ha ok cap good hi cont _ (H51.jump 16 (by decide))
        u.src u.dst u.num u.cur u.idx u.fixed u.root ptr (h.skip skip) (by rw [usedSame skip];exact u.len)
  obtain ⟨f,walk,post⟩ := rest
  exact ⟨f,step48 _ _ (step49 _ _ (step50 _ _ (step51 _ _ (walk)))),post⟩

private theorem compare2 {e : Env} {a : Args} {m : Lantern.Reference.Memory}
    (he : Entry m a) (ha : admitted e m a) (ok : Recent a) (cap : need a ≤ a.room) (good : Good a)
    {i : Nat} (hi : i < a.count) {tail : List Event}
    (cont : ∀ s, Ready e a 33 s → Loop m a (i+1) s → Scanned m a (i+1) s.mem.read8 → Runs e m a s tail)
    (s44 : State) (H44 : Ready e a 44 s44) (u : Loop m a i s44)
    (ptr : get s44 7 = addr (cursor a i)) (h : Scanned m a i s44.mem.read8) (p0 : left m a i 0 = right m a 0) (p1 : left m a i 8 = right m a 8) :
    Runs e m a s44 (test2Log e m a i tail) := by
  have hb := he.bounds
  have hc := he.range hi
  have hr := rootRange he
  have hn := he.num
  have hu := usedBound m a i
  have room : a.out+24+8*a.count ≤ 2^64 := by unfold need at cap;omega
  obtain ⟨step44,H45⟩ := readStep ha (s := s44) H44 13 7 136 (cursor a i+136)
    (by decide) (by unfold lengthOf;decide) rfl (by rw [ptr,← BitVec.ofNat_add]) (fun j hj => (by left;rw [← BitVec.ofNat_add];unfold Within;rw [BitVec.toNat_ofNat,Nat.mod_eq_of_lt (by omega)];omega))
  have val44 : u64At s44.mem.read8 (cursor a i+136) = left m a i 16 := by
    exact (h.fields he cap hi 16 (by decide)).1
  rw [val44] at step44 H45
  let s45 := (put s44 13 (addr (left m a i 16))).advancePC
  obtain ⟨step45,H46⟩ := readStep ha (s := s45) H45 14 12 16 (rootAt a+16)
    (by decide) (by unfold lengthOf;decide) rfl (by have r12 : get s45 12 = addr (rootAt a) := u.root;rw [r12,← BitVec.ofNat_add]) (fun j hj => (by left;rw [← BitVec.ofNat_add];unfold Within;rw [BitVec.toNat_ofNat,Nat.mod_eq_of_lt (by omega)];omega))
  have val45 : u64At s45.mem.read8 (rootAt a+16) = right m a 16 := by
    exact (h.fields he cap hi 16 (by decide)).2
  rw [val45] at step45 H46
  let s46 := (put s45 14 (addr (right m a 16))).advancePC
  let flags46 := (AddWithCarry64 (addr (left m a i 16)) (~~~(addr (right m a 16))) true).2
  let s47 := (s46.setPState flags46).advancePC
  have step46 : Fragment e s46 (s47) (quiet e 46) :=
    single ha.1 H46.mem.loaded H46.running H46.pc (by unfold lengthOf;decide)
      (regOp .SUBS .xzr (r 13) (r 14)) rfl rfl rfl (by
        rw [cmpStep,show get s46 13 = addr (left m a i 16) from rfl,show get s46 14 = addr (right m a 16) from rfl] <;> rfl) (Event.mk.injEq .. |>.mpr ⟨H46.pc,H46.sp,rfl,rfl⟩)
  have H47 := H46.flags flags46
  have step47 : Fragment e s47 (if left m a i 16 = right m a 16 then s47.advancePC else s47.setPC (s47.pc+32)) (quiet e 47) :=
    single ha.1 H47.mem.loaded H47.running H47.pc (by unfold lengthOf;decide)
      (.bCond .NE 32) rfl rfl rfl (by
        change (if ConditionHolds .NE flags46 then s47.setPC (s47.pc+32) else s47.advancePC) = _
        simp only [flags46,condNE,decide_eq_true_eq,ne_eq,natEq _ _
          (show left m a i 16 < 2^64 from u64At_lt ..)
          (show right m a 16 < 2^64 from u64At_lt ..),ite_not]) (Event.mk.injEq .. |>.mpr ⟨H47.pc,H47.sp,rfl,rfl⟩)
  have rest : Runs e m a (if left m a i 16 = right m a 16 then s47.advancePC else s47.setPC (s47.pc+32)) (if left m a i 16 = right m a 16 then test3Log e m a i tail else advanceLog e a i tail) := by
    by_cases p2 : left m a i 16 = right m a 16
    · simp only [ite_eq_left p2]
      exact compare3 he ha ok cap good hi cont _ H47.follow ⟨u.src,u.dst,u.num,u.cur,u.idx,u.len,u.fixed,u.root⟩ ptr h p0 p1 p2
    · simp only [ite_eq_right p2]
      have skip : selected m a i = false := by
        unfold selected
        exact decide_eq_false (fun eq => p2 eq.2.2.1)
      exact advance he ha ok cap good hi cont _ (H47.jump 32 (by decide))
        u.src u.dst u.num u.cur u.idx u.fixed u.root ptr (h.skip skip) (by rw [usedSame skip];exact u.len)
  obtain ⟨f,walk,post⟩ := rest
  exact ⟨f,step44 _ _ (step45 _ _ (step46 _ _ (step47 _ _ (walk)))),post⟩

private theorem compare1 {e : Env} {a : Args} {m : Lantern.Reference.Memory}
    (he : Entry m a) (ha : admitted e m a) (ok : Recent a) (cap : need a ≤ a.room) (good : Good a)
    {i : Nat} (hi : i < a.count) {tail : List Event}
    (cont : ∀ s, Ready e a 33 s → Loop m a (i+1) s → Scanned m a (i+1) s.mem.read8 → Runs e m a s tail)
    (s40 : State) (H40 : Ready e a 40 s40) (u : Loop m a i s40)
    (ptr : get s40 7 = addr (cursor a i)) (h : Scanned m a i s40.mem.read8) (p0 : left m a i 0 = right m a 0) :
    Runs e m a s40 (test1Log e m a i tail) := by
  have hb := he.bounds
  have hc := he.range hi
  have hr := rootRange he
  have hn := he.num
  have hu := usedBound m a i
  have room : a.out+24+8*a.count ≤ 2^64 := by unfold need at cap;omega
  obtain ⟨step40,H41⟩ := readStep ha (s := s40) H40 13 7 128 (cursor a i+128)
    (by decide) (by unfold lengthOf;decide) rfl (by rw [ptr,← BitVec.ofNat_add]) (fun j hj => (by left;rw [← BitVec.ofNat_add];unfold Within;rw [BitVec.toNat_ofNat,Nat.mod_eq_of_lt (by omega)];omega))
  have val40 : u64At s40.mem.read8 (cursor a i+128) = left m a i 8 := by
    exact (h.fields he cap hi 8 (by decide)).1
  rw [val40] at step40 H41
  let s41 := (put s40 13 (addr (left m a i 8))).advancePC
  obtain ⟨step41,H42⟩ := readStep ha (s := s41) H41 14 12 8 (rootAt a+8)
    (by decide) (by unfold lengthOf;decide) rfl (by have r12 : get s41 12 = addr (rootAt a) := u.root;rw [r12,← BitVec.ofNat_add]) (fun j hj => (by left;rw [← BitVec.ofNat_add];unfold Within;rw [BitVec.toNat_ofNat,Nat.mod_eq_of_lt (by omega)];omega))
  have val41 : u64At s41.mem.read8 (rootAt a+8) = right m a 8 := by
    exact (h.fields he cap hi 8 (by decide)).2
  rw [val41] at step41 H42
  let s42 := (put s41 14 (addr (right m a 8))).advancePC
  let flags42 := (AddWithCarry64 (addr (left m a i 8)) (~~~(addr (right m a 8))) true).2
  let s43 := (s42.setPState flags42).advancePC
  have step42 : Fragment e s42 (s43) (quiet e 42) :=
    single ha.1 H42.mem.loaded H42.running H42.pc (by unfold lengthOf;decide)
      (regOp .SUBS .xzr (r 13) (r 14)) rfl rfl rfl (by
        rw [cmpStep,show get s42 13 = addr (left m a i 8) from rfl,show get s42 14 = addr (right m a 8) from rfl] <;> rfl) (Event.mk.injEq .. |>.mpr ⟨H42.pc,H42.sp,rfl,rfl⟩)
  have H43 := H42.flags flags42
  have step43 : Fragment e s43 (if left m a i 8 = right m a 8 then s43.advancePC else s43.setPC (s43.pc+48)) (quiet e 43) :=
    single ha.1 H43.mem.loaded H43.running H43.pc (by unfold lengthOf;decide)
      (.bCond .NE 48) rfl rfl rfl (by
        change (if ConditionHolds .NE flags42 then s43.setPC (s43.pc+48) else s43.advancePC) = _
        simp only [flags42,condNE,decide_eq_true_eq,ne_eq,natEq _ _
          (show left m a i 8 < 2^64 from u64At_lt ..)
          (show right m a 8 < 2^64 from u64At_lt ..),ite_not]) (Event.mk.injEq .. |>.mpr ⟨H43.pc,H43.sp,rfl,rfl⟩)
  have rest : Runs e m a (if left m a i 8 = right m a 8 then s43.advancePC else s43.setPC (s43.pc+48)) (if left m a i 8 = right m a 8 then test2Log e m a i tail else advanceLog e a i tail) := by
    by_cases p1 : left m a i 8 = right m a 8
    · simp only [ite_eq_left p1]
      exact compare2 he ha ok cap good hi cont _ H43.follow ⟨u.src,u.dst,u.num,u.cur,u.idx,u.len,u.fixed,u.root⟩ ptr h p0 p1
    · simp only [ite_eq_right p1]
      have skip : selected m a i = false := by
        unfold selected
        exact decide_eq_false (fun eq => p1 eq.2.1)
      exact advance he ha ok cap good hi cont _ (H43.jump 48 (by decide))
        u.src u.dst u.num u.cur u.idx u.fixed u.root ptr (h.skip skip) (by rw [usedSame skip];exact u.len)
  obtain ⟨f,walk,post⟩ := rest
  exact ⟨f,step40 _ _ (step41 _ _ (step42 _ _ (step43 _ _ (walk)))),post⟩

private theorem compare0 {e : Env} {a : Args} {m : Lantern.Reference.Memory}
    (he : Entry m a) (ha : admitted e m a) (ok : Recent a) (cap : need a ≤ a.room) (good : Good a)
    {i : Nat} (hi : i < a.count) {tail : List Event}
    (cont : ∀ s, Ready e a 33 s → Loop m a (i+1) s → Scanned m a (i+1) s.mem.read8 → Runs e m a s tail)
    (s36 : State) (H36 : Ready e a 36 s36) (u : Loop m a i s36)
    (ptr : get s36 7 = addr (cursor a i)) (h : Scanned m a i s36.mem.read8) :
    Runs e m a s36 (test0Log e m a i tail) := by
  have hb := he.bounds
  have hc := he.range hi
  have hr := rootRange he
  have hn := he.num
  have hu := usedBound m a i
  have room : a.out+24+8*a.count ≤ 2^64 := by unfold need at cap;omega
  obtain ⟨step36,H37⟩ := readStep ha (s := s36) H36 13 7 120 (cursor a i+120)
    (by decide) (by unfold lengthOf;decide) rfl (by rw [ptr,← BitVec.ofNat_add]) (fun j hj => (by left;rw [← BitVec.ofNat_add];unfold Within;rw [BitVec.toNat_ofNat,Nat.mod_eq_of_lt (by omega)];omega))
  have val36 : u64At s36.mem.read8 (cursor a i+120) = left m a i 0 := by
    exact (h.fields he cap hi 0 (by decide)).1
  rw [val36] at step36 H37
  let s37 := (put s36 13 (addr (left m a i 0))).advancePC
  obtain ⟨step37,H38⟩ := readStep ha (s := s37) H37 14 12 0 (rootAt a+0)
    (by decide) (by unfold lengthOf;decide) rfl (by have r12 : get s37 12 = addr (rootAt a) := u.root;rw [r12,← BitVec.ofNat_add]) (fun j hj => (by left;rw [← BitVec.ofNat_add];unfold Within;rw [BitVec.toNat_ofNat,Nat.mod_eq_of_lt (by omega)];omega))
  have val37 : u64At s37.mem.read8 (rootAt a+0) = right m a 0 := by
    exact (h.fields he cap hi 0 (by decide)).2
  rw [val37] at step37 H38
  let s38 := (put s37 14 (addr (right m a 0))).advancePC
  let flags38 := (AddWithCarry64 (addr (left m a i 0)) (~~~(addr (right m a 0))) true).2
  let s39 := (s38.setPState flags38).advancePC
  have step38 : Fragment e s38 (s39) (quiet e 38) :=
    single ha.1 H38.mem.loaded H38.running H38.pc (by unfold lengthOf;decide)
      (regOp .SUBS .xzr (r 13) (r 14)) rfl rfl rfl (by
        rw [cmpStep,show get s38 13 = addr (left m a i 0) from rfl,show get s38 14 = addr (right m a 0) from rfl] <;> rfl) (Event.mk.injEq .. |>.mpr ⟨H38.pc,H38.sp,rfl,rfl⟩)
  have H39 := H38.flags flags38
  have step39 : Fragment e s39 (if left m a i 0 = right m a 0 then s39.advancePC else s39.setPC (s39.pc+64)) (quiet e 39) :=
    single ha.1 H39.mem.loaded H39.running H39.pc (by unfold lengthOf;decide)
      (.bCond .NE 64) rfl rfl rfl (by
        change (if ConditionHolds .NE flags38 then s39.setPC (s39.pc+64) else s39.advancePC) = _
        simp only [flags38,condNE,decide_eq_true_eq,ne_eq,natEq _ _
          (show left m a i 0 < 2^64 from u64At_lt ..)
          (show right m a 0 < 2^64 from u64At_lt ..),ite_not]) (Event.mk.injEq .. |>.mpr ⟨H39.pc,H39.sp,rfl,rfl⟩)
  have rest : Runs e m a (if left m a i 0 = right m a 0 then s39.advancePC else s39.setPC (s39.pc+64)) (if left m a i 0 = right m a 0 then test1Log e m a i tail else advanceLog e a i tail) := by
    by_cases p0 : left m a i 0 = right m a 0
    · simp only [ite_eq_left p0]
      exact compare1 he ha ok cap good hi cont _ H39.follow ⟨u.src,u.dst,u.num,u.cur,u.idx,u.len,u.fixed,u.root⟩ ptr h p0
    · simp only [ite_eq_right p0]
      have skip : selected m a i = false := by
        unfold selected
        exact decide_eq_false (fun eq => p0 eq.1)
      exact advance he ha ok cap good hi cont _ (H39.jump 64 (by decide))
        u.src u.dst u.num u.cur u.idx u.fixed u.root ptr (h.skip skip) (by rw [usedSame skip];exact u.len)
  obtain ⟨f,walk,post⟩ := rest
  exact ⟨f,step36 _ _ (step37 _ _ (step38 _ _ (step39 _ _ (walk)))),post⟩

private theorem scanLoop {e : Env} {a : Args} {m : Lantern.Reference.Memory}
    (he : Entry m a) (ha : admitted e m a) (ok : Recent a) (cap : need a ≤ a.room) (good : Good a)
    (n i : Nat) (count : i+n = a.count)
    (s33 : State) (H33 : Ready e a 33 s33) (u : Loop m a i s33) (h : Scanned m a i s33.mem.read8) :
    Runs e m a s33 (loopLog e m a i n) := by
  induction n generalizing i s33 with
  | zero =>
    have hn := he.num
    let flags33 := (AddWithCarry64 (addr (i)) (~~~(addr (a.count))) true).2
    let s34 := (s33.setPState flags33).advancePC
    have step33 : Fragment e s33 (s34) (quiet e 33) :=
      single ha.1 H33.mem.loaded H33.running H33.pc (by unfold lengthOf;decide)
        (regOp .SUBS .xzr (r 9) (r 5)) rfl rfl rfl (by
          rw [cmpStep,show get s33 9 = addr (i) from u.idx,show get s33 5 = addr (a.count) from u.num] <;> rfl) (Event.mk.injEq .. |>.mpr ⟨H33.pc,H33.sp,rfl,rfl⟩)
    have H34 := H33.flags flags33
    have step34 : Fragment e s34 (if (i) < (a.count) then s34.advancePC else s34.setPC (s34.pc+100)) (quiet e 34) :=
      single ha.1 H34.mem.loaded H34.running H34.pc (by unfold lengthOf;decide)
        (.bCond .CS 100) rfl rfl rfl (by
          change (if ConditionHolds .CS flags33 then s34.setPC (s34.pc+100) else s34.advancePC) = _
          unfold flags33
          simp only [ConditionHolds,subC,← Nat.not_lt,ite_not,decide_eq_true_eq,
            BitVec.toNat_ofNat,Nat.mod_eq_of_lt (show (i) < 2^64 from by omega),
            Nat.mod_eq_of_lt (show (a.count) < 2^64 from by omega)]) (Event.mk.injEq .. |>.mpr ⟨H34.pc,H34.sp,rfl,rfl⟩)
    have lt : ¬i < a.count := by omega
    rw [ite_eq_right lt] at step34
    have eq : i = a.count := by omega
    subst i
    have rest := publishList he ha ok cap good _ (H34.jump 100 (by decide)) h u.dst u.fixed u.len
    obtain ⟨f,walk,post⟩ := rest
    exact ⟨f,step33 _ _ (step34 _ _ (walk)),post⟩
  | succ n ih =>
    have hn := he.num
    let flags33 := (AddWithCarry64 (addr (i)) (~~~(addr (a.count))) true).2
    let s34 := (s33.setPState flags33).advancePC
    have step33 : Fragment e s33 (s34) (quiet e 33) :=
      single ha.1 H33.mem.loaded H33.running H33.pc (by unfold lengthOf;decide)
        (regOp .SUBS .xzr (r 9) (r 5)) rfl rfl rfl (by
          rw [cmpStep,show get s33 9 = addr (i) from u.idx,show get s33 5 = addr (a.count) from u.num] <;> rfl) (Event.mk.injEq .. |>.mpr ⟨H33.pc,H33.sp,rfl,rfl⟩)
    have H34 := H33.flags flags33
    have step34 : Fragment e s34 (if (i) < (a.count) then s34.advancePC else s34.setPC (s34.pc+100)) (quiet e 34) :=
      single ha.1 H34.mem.loaded H34.running H34.pc (by unfold lengthOf;decide)
        (.bCond .CS 100) rfl rfl rfl (by
          change (if ConditionHolds .CS flags33 then s34.setPC (s34.pc+100) else s34.advancePC) = _
          unfold flags33
          simp only [ConditionHolds,subC,← Nat.not_lt,ite_not,decide_eq_true_eq,
            BitVec.toNat_ofNat,Nat.mod_eq_of_lt (show (i) < 2^64 from by omega),
            Nat.mod_eq_of_lt (show (a.count) < 2^64 from by omega)]) (Event.mk.injEq .. |>.mpr ⟨H34.pc,H34.sp,rfl,rfl⟩)
    have hi : i < a.count := by omega
    rw [ite_eq_left hi] at step34
    let s35 := s34.advancePC
    have H35 := H34.follow
    let s36 := (put s35 7 (addr (cursor a i))).advancePC
    obtain ⟨step35,H36⟩ := logicalStep ha (s := s35) H35 7 (addr (cursor a i))
      (by decide) (by unfold lengthOf;decide) (regOp .ADD (r 7) (r 0) (r 8)) rfl (by
        rw [addRegStep,show get s35 0 = addr a.state from u.src,
          show get s35 8 = addr (pos a i) from u.cur,← BitVec.ofNat_add];rfl)
      (Event.mk.injEq .. |>.mpr ⟨H35.pc,H35.sp,rfl,rfl⟩) rfl rfl
    have rest := compare0 he ha ok cap good hi (ih (i+1) (by omega)) _ H36 ⟨u.src,u.dst,u.num,u.cur,u.idx,u.len,u.fixed,u.root⟩ rfl h
    obtain ⟨f,walk,post⟩ := rest
    exact ⟨f,step33 _ _ (step34 _ _ (step35 _ _ (walk))),post⟩

private theorem lookup {e : Env} {a : Args} {m : Lantern.Reference.Memory}
    (he : Entry m a) (ha : admitted e m a) (ok : Recent a) (cap : need a ≤ a.room) (ne : a.count ≠ 0)
    (s20 : State) (H20 : Ready e a 20 s20) (mem : s20.mem.read8 = m)
    (x0 : get s20 0 = addr a.state) (x2 : get s20 2 = addr a.out)
    (x4 : get s20 4 = addr (headAt a)) (x5 : get s20 5 = addr a.count)
    (x6 : get s20 6 = addr a.query.toNat) (x10 : get s20 10 = 0) (x11 : get s20 11 = addr 24) :
    Runs e m a s20 (lookupLog e m a) := by
  have hb := he.bounds
  have hf := recent ok
  have hs := a.slot.toNat_lt
  let s21 := (put s20 6 (addr (first a))).advancePC
  obtain ⟨step20,H21⟩ := logicalStep ha (s := s20) H20 6 (addr (first a))
    (by decide) (by unfold lengthOf;decide) (.bitfield .W64 .UBFM (r 6) (r 6) (64-log2SlotsPerEpoch (shape a)) (63-log2SlotsPerEpoch (shape a))) rfl (by
      have shift : ∀ p, e.prog.evalInst (instruction p 20) s20 =
          (put s20 6 (get s20 6 <<< log2SlotsPerEpoch p)).advancePC := by
        intro p;cases p <;> rfl
      change e.prog.evalInst (instruction (shape a) 20) s20 = _
      rw [shift,x6,scaledSlot])
    (Event.mk.injEq .. |>.mpr ⟨H20.pc,H20.sp,rfl,rfl⟩) rfl rfl
  obtain ⟨step21,H22⟩ := readStep ha (s := s21) H21 7 0 48 (a.state+48)
    (by decide) (by unfold lengthOf;decide) rfl (by have src : get s21 0 = addr a.state := x0;rw [src,← BitVec.ofNat_add]) (fun j hj => (by left;rw [← BitVec.ofNat_add];unfold Within;rw [BitVec.toNat_ofNat,Nat.mod_eq_of_lt (by omega)];omega))
  have val21 : u64At s21.mem.read8 (a.state+48) = a.slot.toNat := by
    change u64At s20.mem.read8 _ = _;rw [mem,he.slotEq]
  rw [val21] at step21 H22
  let s22 := (put s21 7 (addr (a.slot.toNat))).advancePC
  let flags22 := (AddWithCarry64 (addr (first a)) (~~~(addr (a.slot.toNat))) true).2
  let s23 := (s22.setPState flags22).advancePC
  have step22 : Fragment e s22 (s23) (quiet e 22) :=
    single ha.1 H22.mem.loaded H22.running H22.pc (by unfold lengthOf;decide)
      (regOp .SUBS .xzr (r 6) (r 7)) rfl rfl rfl (by
        rw [cmpStep,show get s22 6 = addr (first a) from rfl,show get s22 7 = addr (a.slot.toNat) from rfl] <;> rfl) (Event.mk.injEq .. |>.mpr ⟨H22.pc,H22.sp,rfl,rfl⟩)
  have H23 := H22.flags flags22
  have step23 : Fragment e s23 (if (first a) < (a.slot.toNat) then s23.advancePC else s23.setPC (s23.pc+160)) (quiet e 23) :=
    single ha.1 H23.mem.loaded H23.running H23.pc (by unfold lengthOf;decide)
      (.bCond .CS 160) rfl rfl rfl (by
        change (if ConditionHolds .CS flags22 then s23.setPC (s23.pc+160) else s23.advancePC) = _
        unfold flags22
        simp only [ConditionHolds,subC,← Nat.not_lt,ite_not,decide_eq_true_eq,
          BitVec.toNat_ofNat,Nat.mod_eq_of_lt (show (first a) < 2^64 from by omega),
          Nat.mod_eq_of_lt (show (a.slot.toNat) < 2^64 from by omega)]) (Event.mk.injEq .. |>.mpr ⟨H23.pc,H23.sp,rfl,rfl⟩)
  have rest : Runs e m a (if (first a) < (a.slot.toNat) then s23.advancePC else s23.setPC (s23.pc+160)) (if first a < a.slot.toNat then
      quiet e 24 :: quiet e 25 :: quiet e 26 :: quiet e 27 :: (if first a+hist a < 2^64 then quiet e 28 :: quiet e 29 :: quiet e 30 :: readLog e 31 (headAt a) :: quiet e 32 :: loopLog e m a 0 a.count
        else quiet e 65 :: quiet e 66 :: []) else quiet e 63 :: quiet e 64 :: []) := by
    by_cases earlier : first a < a.slot.toNat
    case neg =>
      simp only [ite_eq_right earlier]
      apply finish63 ha _ (H23.jump 160 (by decide))
      change Post m a 2 s20.mem.read8;rw [mem];exact unavailable he ok cap ne earlier
    simp only [ite_eq_left earlier]
    let s24 := s23.advancePC
    have H24 := H23.follow
    let s25 := (put s24 12 (addr (hist a))).advancePC
    obtain ⟨step24,H25⟩ := logicalStep ha (s := s24) H24 12 (addr (hist a))
      (by decide) (by unfold lengthOf;decide) (movZ 12 (BitVec.ofNat 16 (slotsPerHistoricalRoot (shape a)))) rfl (by
        change e.prog.evalInst (instruction (shape a) 24) s24 = _
        unfold hist;cases shape a <;> rfl)
      (Event.mk.injEq .. |>.mpr ⟨H24.pc,H24.sp,rfl,rfl⟩) rfl rfl
    let s26 := (put s25 13 (addr (sum a))).advancePC
    obtain ⟨step25,H26⟩ := logicalStep ha (s := s25) H25 13 (addr (sum a))
      (by decide) (by unfold lengthOf;decide) (regOp .ADD (r 13) (r 6) (r 12)) rfl (by
        rw [addRegStep,show get s25 6 = addr (first a) from rfl,
          show get s25 12 = addr (hist a) from rfl,sum_eq])
      (Event.mk.injEq .. |>.mpr ⟨H25.pc,H25.sp,rfl,rfl⟩) rfl rfl
    let flags26 := (AddWithCarry64 (addr (sum a)) (~~~(addr (first a))) true).2
    let s27 := (s26.setPState flags26).advancePC
    have step26 : Fragment e s26 (s27) (quiet e 26) :=
      single ha.1 H26.mem.loaded H26.running H26.pc (by unfold lengthOf;decide)
        (regOp .SUBS .xzr (r 13) (r 6)) rfl rfl rfl (by
          rw [cmpStep,show get s26 13 = addr (sum a) from rfl,show get s26 6 = addr (first a) from rfl] <;> rfl) (Event.mk.injEq .. |>.mpr ⟨H26.pc,H26.sp,rfl,rfl⟩)
    have H27 := H26.flags flags26
    have step27 : Fragment e s27 (if (sum a) < (first a) then s27.setPC (s27.pc+152) else s27.advancePC) (quiet e 27) :=
      single ha.1 H27.mem.loaded H27.running H27.pc (by unfold lengthOf;decide)
        (.bCond .CC 152) rfl rfl rfl (by
          change (if ConditionHolds .CC flags26 then s27.setPC (s27.pc+152) else s27.advancePC) = _
          unfold flags26
          simp only [condCC,BitVec.lt_def,decide_eq_true_eq,
            BitVec.toNat_ofNat,Nat.mod_eq_of_lt (show (sum a) < 2^64 from sum_lt a),
            Nat.mod_eq_of_lt (show (first a) < 2^64 from by omega)]) (Event.mk.injEq .. |>.mpr ⟨H27.pc,H27.sp,rfl,rfl⟩)
    have rest : Runs e m a (if (sum a) < (first a) then s27.setPC (s27.pc+152) else s27.advancePC) (if first a+hist a < 2^64 then
        quiet e 28 :: quiet e 29 :: quiet e 30 :: readLog e 31 (headAt a) :: quiet e 32 :: loopLog e m a 0 a.count else quiet e 65 :: quiet e 66 :: []) := by
      simp only [carry ok,ite_not]
      by_cases safe : first a+hist a < 2^64
      case neg =>
        simp only [ite_eq_right safe]
        apply finish65 ha _ (H27.jump 152 (by decide))
        change Post m a 4 s20.mem.read8;rw [mem];exact overflow he ok cap ne earlier safe
      simp only [ite_eq_left safe]
      let s28 := s27.advancePC
      have H28 := H27.follow
      let s29 := (put s28 6 (addr (first a % hist a))).advancePC
      obtain ⟨step28,H29⟩ := logicalStep ha (s := s28) H28 6 (addr (first a % hist a))
        (by decide) (by unfold lengthOf;decide) (.logicalImm .W64 .AND (r 6) (r 6) (addr (slotsPerHistoricalRoot (shape a)-1))) rfl (by
          change (put s28 6 (addr (first a) &&& addr (hist a-1))).advancePC = _
          rw [masked ok])
        (Event.mk.injEq .. |>.mpr ⟨H28.pc,H28.sp,rfl,rfl⟩) rfl rfl
      let s30 := (put s29 12 (addr (a.state+184))).advancePC
      obtain ⟨step29,H30⟩ := logicalStep ha (s := s29) H29 12 (addr (a.state+184))
        (by decide) (by unfold lengthOf;decide) (immOp .ADD 12 0 184) rfl (by
          change (put s29 12 (AddWithCarry64 (get s29 0) 184 false).1).advancePC = _
          rw [addWithCarry64_false_res,show get s29 0 = addr (a.state) from x0]
          change (put s29 12 (addr (a.state) + addr 184)).advancePC = _
          rw [← BitVec.ofNat_add])
        (Event.mk.injEq .. |>.mpr ⟨H29.pc,H29.sp,rfl,rfl⟩) rfl rfl
      let s31 := (put s30 12 (addr (rootAt a))).advancePC
      obtain ⟨step30,H31⟩ := logicalStep ha (s := s30) H30 12 (addr (rootAt a))
        (by decide) (by unfold lengthOf;decide) (.addSubShift .W64 .ADD (r 12) (r 12) (r 6) .LSL 5) rfl (by
          have effect : e.prog.evalInst (instruction (shape a) 30) s30 =
              (put s30 12 (get s30 12 + (get s30 6 <<< 5))).advancePC := by
            simp [instruction,Program.evalInst,execInstWithSvc,evalAddSub,State.writeReg,State.readReg,addWithCarry64_false_res] <;> rfl
          change e.prog.evalInst (instruction (shape a) 30) s30 = _
          rw [effect,show get s30 12 = addr (a.state+184) from rfl,
            show get s30 6 = addr (first a % hist a) from rfl,rootShift,← BitVec.ofNat_add];rfl)
        (Event.mk.injEq .. |>.mpr ⟨H30.pc,H30.sp,rfl,rfl⟩) rfl rfl
      obtain ⟨step31,H32⟩ := readStep ha (s := s31) H31 8 4 0 (headAt a)
        (by decide) (by unfold lengthOf;decide) rfl (by have ptr : get s31 4 = addr (headAt a) := x4;rw [ptr,← BitVec.ofNat_add,Nat.add_zero]) (fun j hj => (by left;rw [← BitVec.ofNat_add];unfold Within;rw [BitVec.toNat_ofNat,Nat.mod_eq_of_lt (by omega)];omega))
      have val31 : u64At s31.mem.read8 (headAt a) = pos a 0 := by
        change u64At s20.mem.read8 _ = _;rw [mem];exact he.layout.offsetEq
      rw [val31] at step31 H32
      let s32 := (put s31 8 (addr (pos a 0))).advancePC
      let s33 := (put s32 9 (0)).advancePC
      obtain ⟨step32,H33⟩ := logicalStep ha (s := s32) H32 9 (0)
        (by decide) (by unfold lengthOf;decide) (movZ 9 0) rfl (movZStep ..)
        (Event.mk.injEq .. |>.mpr ⟨H32.pc,H32.sp,rfl,rfl⟩) rfl rfl
      have rest := scanLoop he ha ok cap (.inr ⟨earlier,safe⟩) a.count 0 (by omega) _ H33
        ⟨x0,x2,x5,rfl,rfl,x10,x11,rfl⟩ (by change Scanned m a 0 s20.mem.read8;rw [mem];exact start ..)
      obtain ⟨f,walk,post⟩ := rest
      exact ⟨f,step28 _ _ (step29 _ _ (step30 _ _ (step31 _ _ (step32 _ _ (walk))))),post⟩
    obtain ⟨f,walk,post⟩ := rest
    exact ⟨f,step24 _ _ (step25 _ _ (step26 _ _ (step27 _ _ (walk)))),post⟩
  obtain ⟨f,walk,post⟩ := rest
  exact ⟨f,step20 _ _ (step21 _ _ (step22 _ _ (step23 _ _ (walk)))),post⟩

private theorem selectList {e : Env} {a : Args} {m : Lantern.Reference.Memory}
    (he : Entry m a) (ha : admitted e m a) (ok : Recent a)
    (s12 : State) (H12 : Ready e a 12 s12) (mem : s12.mem.read8 = m)
    (x0 : get s12 0 = addr a.state) (x2 : get s12 2 = addr a.out)
    (x4 : get s12 4 = addr (headAt a)) (x6 : get s12 6 = addr a.query.toNat) :
    Runs e m a s12 (selectedLog e m a) := by
  have hb := he.bounds
  have hn := he.num
  obtain ⟨step12,H13⟩ := readStep ha (s := s12) H12 5 4 8 (headAt a+8)
    (by decide) (by unfold lengthOf;decide) rfl (by rw [x4,← BitVec.ofNat_add]) (fun j hj => (by left;rw [← BitVec.ofNat_add];unfold Within;rw [BitVec.toNat_ofNat,Nat.mod_eq_of_lt (by omega)];omega))
  have val12 : u64At s12.mem.read8 (headAt a+8) = a.count := by
    rw [mem];exact he.layout.countEq
  rw [val12] at step12 H13
  let s13 := (put s12 5 (addr (a.count))).advancePC
  let s14 := (put s13 11 (addr 24)).advancePC
  obtain ⟨step13,H14⟩ := logicalStep ha (s := s13) H13 11 (addr 24)
    (by decide) (by unfold lengthOf;decide) (movZ 11 24) rfl (movZStep ..)
    (Event.mk.injEq .. |>.mpr ⟨H13.pc,H13.sp,rfl,rfl⟩) rfl rfl
  let s15 := (put s14 12 (addr (24+8*(a.count)))).advancePC
  obtain ⟨step14,H15⟩ := logicalStep ha (s := s14) H14 12 (addr (24+8*(a.count)))
    (by decide) (by unfold lengthOf;decide) (.addSubShift .W64 .ADD (r 12) (r 11) (r 5) .LSL 3) rfl (by
      have effect : e.prog.evalInst (.addSubShift .W64 .ADD (r 12) (r 11) (r 5) .LSL 3) s14 =
          (put s14 12 (get s14 11 + (get s14 5 <<< 3))).advancePC := by
        simp [Program.evalInst,execInstWithSvc,evalAddSub,State.writeReg,State.readReg,addWithCarry64_false_res] <;> rfl
      rw [effect,show get s14 11 = addr (24) from rfl,show get s14 5 = addr (a.count) from rfl,scaled _ _ (by omega)])
    (Event.mk.injEq .. |>.mpr ⟨H14.pc,H14.sp,rfl,rfl⟩) rfl rfl
  obtain ⟨step15,H16⟩ := readStep ha (s := s15) H15 7 2 0 (a.out)
    (by decide) (by unfold lengthOf;decide) rfl (by have out : get s15 2 = addr a.out := x2;rw [out,← BitVec.ofNat_add,Nat.add_zero]) (fun j hj => (by right;right;rw [← BitVec.ofNat_add];unfold Within;rw [BitVec.toNat_ofNat,Nat.mod_eq_of_lt (by omega)];omega))
  have val15 : u64At s15.mem.read8 (a.out) = a.room := by
    change u64At s12.mem.read8 _ = _;rw [mem,he.sizeEq]
  rw [val15] at step15 H16
  let s16 := (put s15 7 (addr (a.room))).advancePC
  let flags16 := (AddWithCarry64 (addr (a.room)) (~~~(addr (need a))) true).2
  let s17 := (s16.setPState flags16).advancePC
  have step16 : Fragment e s16 (s17) (quiet e 16) :=
    single ha.1 H16.mem.loaded H16.running H16.pc (by unfold lengthOf;decide)
      (regOp .SUBS .xzr (r 7) (r 12)) rfl rfl rfl (by
        rw [cmpStep,show get s16 7 = addr (a.room) from rfl,show get s16 12 = addr (need a) from rfl] <;> rfl) (Event.mk.injEq .. |>.mpr ⟨H16.pc,H16.sp,rfl,rfl⟩)
  have H17 := H16.flags flags16
  have step17 : Fragment e s17 (if (a.room) < (need a) then s17.setPC (s17.pc+208) else s17.advancePC) (quiet e 17) :=
    single ha.1 H17.mem.loaded H17.running H17.pc (by unfold lengthOf;decide)
      (.bCond .CC 208) rfl rfl rfl (by
        change (if ConditionHolds .CC flags16 then s17.setPC (s17.pc+208) else s17.advancePC) = _
        unfold flags16
        simp only [condCC,BitVec.lt_def,decide_eq_true_eq,
          BitVec.toNat_ofNat,Nat.mod_eq_of_lt (show (a.room) < 2^64 from by rw [← he.sizeEq];exact u64At_lt ..),
          Nat.mod_eq_of_lt (show (need a) < 2^64 from by omega)]) (Event.mk.injEq .. |>.mpr ⟨H17.pc,H17.sp,rfl,rfl⟩)
  have rest : Runs e m a (if (a.room) < (need a) then s17.setPC (s17.pc+208) else s17.advancePC) (if a.room < need a then quiet e 69 :: quiet e 70 :: [] else
      quiet e 18 :: quiet e 19 :: (if a.count = 0 then endLog e a else lookupLog e m a)) := by
    by_cases bad : a.room < need a
    · simp only [ite_eq_left bad]
      apply finish69 ha _ (H17.jump 208 (by decide))
      change Post m a 1 s12.mem.read8;rw [mem];exact short m ok bad
    simp only [ite_eq_right bad]
    have cap : need a ≤ a.room := by omega
    let s18 := s17.advancePC
    have H18 := H17.follow
    let s19 := (put s18 10 (0)).advancePC
    obtain ⟨step18,H19⟩ := logicalStep ha (s := s18) H18 10 (0)
      (by decide) (by unfold lengthOf;decide) (movZ 10 0) rfl (movZStep ..)
      (Event.mk.injEq .. |>.mpr ⟨H18.pc,H18.sp,rfl,rfl⟩) rfl rfl
    have step19 : Fragment e s19 (if a.count = 0 then s19.setPC (s19.pc+160) else s19.advancePC) (quiet e 19) :=
      single ha.1 H19.mem.loaded H19.running H19.pc (by unfold lengthOf;decide)
        (.cbz .W64 false (r 5) 160) rfl rfl rfl (by
          change (if addr a.count == 0 then s19.setPC (s19.pc+160) else s19.advancePC) = _
          have zero : addr a.count = 0 ↔ a.count = 0 := natEq _ 0 (by omega) (by decide)
          simp only [beq_iff_eq,zero]) (Event.mk.injEq .. |>.mpr ⟨H19.pc,H19.sp,rfl,rfl⟩)
    have rest : Runs e m a (if a.count = 0 then s19.setPC (s19.pc+160) else s19.advancePC) (if a.count = 0 then endLog e a else lookupLog e m a) := by
      by_cases hz : a.count = 0
      · simp only [ite_eq_left hz]
        exact publishList he ha ok cap (.inl hz) _ (H19.jump 160 (by decide))
          (by change Scanned m a a.count s12.mem.read8;rw [hz,mem];exact start ..)
          x2 rfl (by rw [hz];rfl)
      · simp only [ite_eq_right hz]
        exact lookup he ha ok cap hz _ H19.follow mem x0 x2 x4 rfl x6 rfl rfl
    obtain ⟨f,walk,post⟩ := rest
    exact ⟨f,step18 _ _ (step19 _ _ (walk)),post⟩
  obtain ⟨f,walk,post⟩ := rest
  exact ⟨f,step12 _ _ (step13 _ _ (step14 _ _ (step15 _ _ (step16 _ _ (step17 _ _ (walk)))))),post⟩
theorem execution (e : Env) (m : Lantern.Reference.Memory) (a : Args)
    (he : Entry m a) (ha : admitted e m a) :
    Runs e m a e.state (footprint e m a) := by
  let s0 := e.state
  have H0 : Ready e a 0 s0 :=
    ⟨by simpa [s0,pcAt,ha.1.offset] using ha.2.pc,ha.2.running,
      ⟨ha.2.loaded,fun _ => rfl,fun _ h => h⟩,rfl,rfl,fun _ _ _ => rfl⟩
  have mem : s0.mem.read8 = m := funext ha.2.memory
  have x0 : get s0 0 = addr a.state := ha.2.argRegs 0 (by simp [argsList])
  have x1 : get s0 1 = addr a.epoch := ha.2.argRegs 1 (by simp [argsList])
  have hb := he.bounds
  have x2 : get s0 2 = addr a.out := ha.2.argRegs 2 (by simp [argsList])
  have be := EpochBounds a
  have bq := a.query.toNat_lt
  obtain ⟨step0,H1⟩ := readStep ha (s := s0) H0 3 0 48 (a.state+48)
    (by decide) (by unfold lengthOf;decide) rfl (by rw [x0,← BitVec.ofNat_add]) (fun j hj => (by left;rw [← BitVec.ofNat_add];unfold Within;rw [BitVec.toNat_ofNat,Nat.mod_eq_of_lt (by omega)];omega))
  have val0 : u64At s0.mem.read8 (a.state+48) = a.slot.toNat := by
    rw [mem,he.slotEq]
  rw [val0] at step0 H1
  let s1 := (put s0 3 (addr (a.slot.toNat))).advancePC
  let s2 := (put s1 3 (addr (current a))).advancePC
  obtain ⟨step1,H2⟩ := logicalStep ha (s := s1) H1 3 (addr (current a))
    (by decide) (by unfold lengthOf;decide) (.bitfield .W64 .UBFM (r 3) (r 3) (log2SlotsPerEpoch (shape a)) 63) rfl (by
      have shift : ∀ p, e.prog.evalInst (instruction p 1) s1 =
          (put s1 3 (get s1 3 >>> log2SlotsPerEpoch p)).advancePC := by
        intro p;cases p <;> rfl
      change e.prog.evalInst (instruction (shape a) 1) s1 = _
      rw [shift,show get s1 3 = addr a.slot.toNat from rfl]
      have eq : addr a.slot.toNat >>> log2SlotsPerEpoch (shape a) = addr (current a) := by
        apply BitVec.eq_of_toNat_eq
        rw [BitVec.toNat_ushiftRight,BitVec.toNat_ofNat,BitVec.toNat_ofNat,
          Nat.mod_eq_of_lt a.slot.toNat_lt,Nat.mod_eq_of_lt (EpochBounds a).1];rfl
      rw [eq])
    (Event.mk.injEq .. |>.mpr ⟨H1.pc,H1.sp,rfl,rfl⟩) rfl rfl
  obtain ⟨step2,H3⟩ := readStep ha (s := s2) H2 6 1 0 (a.epoch)
    (by decide) (by unfold lengthOf;decide) rfl (by have arg : get s2 1 = addr a.epoch := x1;rw [arg,← BitVec.ofNat_add,Nat.add_zero]) (fun j hj => (by right;left;rw [← BitVec.ofNat_add];unfold Within;rw [BitVec.toNat_ofNat,Nat.mod_eq_of_lt (by omega)];omega))
  have val2 : u64At s2.mem.read8 (a.epoch) = a.query.toNat := by
    change u64At s0.mem.read8 _ = _;rw [mem,he.epochEq]
  rw [val2] at step2 H3
  let s3 := (put s2 6 (addr (a.query.toNat))).advancePC
  let s4 := (put s3 4 (addr (a.state+curRef (shape a)/4096*4096))).advancePC
  obtain ⟨step3,H4⟩ := logicalStep ha (s := s3) H3 4 (addr (a.state+curRef (shape a)/4096*4096))
    (by decide) (by unfold lengthOf;decide) (high 4 (curRef (shape a))) rfl (by
      have eq : ∀ p, e.prog.evalInst (high 4 (curRef p)) s3 =
          (put s3 4 (get s3 0 + addr (curRef p/4096*4096))).advancePC := by
        intro p; cases p <;> simp [Program.evalInst,execInstWithSvc,evalAddSub,State.writeReg,
          State.readReg,addWithCarry64_false_res] <;> rfl
      have state : get s3 0 = addr a.state := x0
      rw [eq,state,← BitVec.ofNat_add])
    (Event.mk.injEq .. |>.mpr ⟨H3.pc,H3.sp,rfl,rfl⟩) rfl rfl
  let s5 := (put s4 4 (addr (curHead a))).advancePC
  obtain ⟨step4,H5⟩ := logicalStep ha (s := s4) H4 4 (addr (curHead a))
    (by decide) (by unfold lengthOf;decide) (immOp .ADD 4 4 (BitVec.ofNat 12 (curRef (shape a)%4096))) rfl (by
      have eq : ∀ p, e.prog.evalInst (instruction p 4) s4 =
          (put s4 4 (get s4 4 + addr (curRef p%4096))).advancePC := by
        intro p;cases p <;> simp [instruction,immOp,Program.evalInst,execInstWithSvc,
          evalAddSub,State.writeReg,State.readReg,addWithCarry64_false_res] <;> rfl
      change e.prog.evalInst (instruction (shape a) 4) s4 = _
      rw [eq,show get s4 4 = addr (a.state+curRef (shape a)/4096*4096) from rfl,← BitVec.ofNat_add]
      unfold curHead;cases shape a <;> simp [Nat.add_assoc,curRef])
    (Event.mk.injEq .. |>.mpr ⟨H4.pc,H4.sp,rfl,rfl⟩) rfl rfl
  let flags5 := (AddWithCarry64 (addr a.query.toNat) (~~~(addr (current a))) true).2
  let s6 := (s5.setPState flags5).advancePC
  have step5 : Fragment e s5 (s6) (quiet e 5) :=
    single ha.1 H5.mem.loaded H5.running H5.pc (by unfold lengthOf;decide)
      (regOp .SUBS .xzr (r 6) (r 3)) rfl rfl rfl (by
        rw [cmpStep,show get s5 6 = addr a.query.toNat from rfl,show get s5 3 = addr (current a) from rfl] <;> rfl) (Event.mk.injEq .. |>.mpr ⟨H5.pc,H5.sp,rfl,rfl⟩)
  have H6 := H5.flags flags5
  have step6 : Fragment e s6 (if a.query.toNat = current a then s6.setPC (s6.pc+24) else s6.advancePC) (quiet e 6) :=
    single ha.1 H6.mem.loaded H6.running H6.pc (by unfold lengthOf;decide)
      (.bCond .EQ 24) rfl rfl rfl (by
        change (if ConditionHolds .EQ flags5 then s6.setPC (s6.pc+24) else s6.advancePC) = _
        simp only [flags5,condEQ,decide_eq_true_eq,natEq _ _ bq be.1]) (Event.mk.injEq .. |>.mpr ⟨H6.pc,H6.sp,rfl,rfl⟩)
  have rest : Runs e m a (if a.query.toNat = current a then s6.setPC (s6.pc+24) else s6.advancePC) (if a.query.toNat = current a then selectedLog e m a else olderLog e m a) := by
    by_cases now : a.query.toNat = current a
    · simp only [ite_eq_left now]
      exact selectList he ha (.inr now) _ (H6.jump 24 (by decide)) mem x0 x2
        (by unfold headAt;rw [ite_eq_left now];rfl) rfl
    simp only [ite_eq_right now,olderLog]
    let s7 := s6.advancePC
    have H7 := H6.follow
    have step7 : Fragment e s7 (if current a < a.query.toNat then s7.setPC (s7.pc+240) else s7.advancePC) (quiet e 7) :=
      single ha.1 H7.mem.loaded H7.running H7.pc (by unfold lengthOf;decide)
        (.bCond .HI 240) rfl rfl rfl (by
          change (if ConditionHolds .HI flags5 then s7.setPC (s7.pc+240) else s7.advancePC) = _
          simp only [flags5,condHI,decide_eq_true_eq,BitVec.toNat_ofNat,Nat.mod_eq_of_lt bq,Nat.mod_eq_of_lt be.1]) (Event.mk.injEq .. |>.mpr ⟨H7.pc,H7.sp,rfl,rfl⟩)
    have rest : Runs e m a (if current a < a.query.toNat then s7.setPC (s7.pc+240) else s7.advancePC) (if current a < a.query.toNat then invalidLog e else
        quiet e 8 :: quiet e 9 :: quiet e 10 :: (if a.query.toNat = prev a then quiet e 11 :: selectedLog e m a else invalidLog e)) := by
      by_cases future : current a < a.query.toNat
      · simp only [ite_eq_left future]
        apply finish67 ha _ (H7.jump 240 (by decide))
        change Post m a 3 s0.mem.read8;rw [mem];exact invalid m (by unfold Recent prev;omega)
      simp only [ite_eq_right future]
      let s8 := s7.advancePC
      have H8 := H7.follow
      let s9 := (put s8 3 (addr (prev a))).advancePC
      obtain ⟨step8,H9⟩ := logicalStep ha (s := s8) H8 3 (addr (prev a))
        (by decide) (by unfold lengthOf;decide) (immOp .SUB 3 3 1) rfl (by
          change (put s8 3 (AddWithCarry64 (addr (current a)) (~~~1) true).1).advancePC = _
          rw [subResult]
          have eq : current a = prev a + 1 := by unfold prev;omega
          unfold addr;rw [eq,BitVec.ofNat_add];simp [BitVec.add_sub_cancel])
        (Event.mk.injEq .. |>.mpr ⟨H8.pc,H8.sp,rfl,rfl⟩) rfl rfl
      let flags9 := (AddWithCarry64 (addr a.query.toNat) (~~~(addr (prev a))) true).2
      let s10 := (s9.setPState flags9).advancePC
      have step9 : Fragment e s9 (s10) (quiet e 9) :=
        single ha.1 H9.mem.loaded H9.running H9.pc (by unfold lengthOf;decide)
          (regOp .SUBS .xzr (r 6) (r 3)) rfl rfl rfl (by
            rw [cmpStep,show get s9 6 = addr a.query.toNat from rfl,show get s9 3 = addr (prev a) from rfl] <;> rfl) (Event.mk.injEq .. |>.mpr ⟨H9.pc,H9.sp,rfl,rfl⟩)
      have H10 := H9.flags flags9
      have step10 : Fragment e s10 (if a.query.toNat = prev a then s10.advancePC else s10.setPC (s10.pc+228)) (quiet e 10) :=
        single ha.1 H10.mem.loaded H10.running H10.pc (by unfold lengthOf;decide)
          (.bCond .NE 228) rfl rfl rfl (by
            change (if ConditionHolds .NE flags9 then s10.setPC (s10.pc+228) else s10.advancePC) = _
            simp only [flags9,condNE,decide_eq_true_eq,ne_eq,natEq _ _ bq (by omega : prev a < 2^64),ite_not]) (Event.mk.injEq .. |>.mpr ⟨H10.pc,H10.sp,rfl,rfl⟩)
      have rest : Runs e m a (if a.query.toNat = prev a then s10.advancePC else s10.setPC (s10.pc+228)) (if a.query.toNat = prev a then quiet e 11 :: selectedLog e m a else invalidLog e) := by
        by_cases old : a.query.toNat = prev a
        · simp only [ite_eq_left old]
          let s11 := s10.advancePC
          have H11 := H10.follow
          let s12 := (put s11 4 (addr (headAt a))).advancePC
          obtain ⟨step11,H12⟩ := logicalStep ha (s := s11) H11 4 (addr (headAt a))
            (by decide) (by unfold lengthOf;decide) (immOp .SUB 4 4 16) rfl (by
              change (put s11 4 (AddWithCarry64 (addr (curHead a)) (~~~16) true).1).advancePC = _
              rw [subResult]
              have eq : curHead a = headAt a + 16 := by unfold headAt;rw [ite_eq_right now];omega
              unfold addr;rw [eq,BitVec.ofNat_add];simp [BitVec.add_sub_cancel])
            (Event.mk.injEq .. |>.mpr ⟨H11.pc,H11.sp,rfl,rfl⟩) rfl rfl
          have rest := selectList he ha (.inl old) _ H12 mem x0 x2 rfl rfl
          obtain ⟨f,walk,post⟩ := rest
          exact ⟨f,step11 _ _ (walk),post⟩
        · simp only [ite_eq_right old]
          apply finish67 ha _ (H10.jump 228 (by decide))
          change Post m a 3 s0.mem.read8;rw [mem];exact invalid m (by unfold Recent;omega)
      obtain ⟨f,walk,post⟩ := rest
      exact ⟨f,step8 _ _ (step9 _ _ (step10 _ _ (walk))),post⟩
    obtain ⟨f,walk,post⟩ := rest
    exact ⟨f,step7 _ _ (walk),post⟩
  obtain ⟨f,walk,post⟩ := rest
  exact ⟨f,step0 _ _ (step1 _ _ (step2 _ _ (step3 _ _ (step4 _ _ (step5 _ _ (step6 _ _ (walk))))))),post⟩



theorem safety (e : Env) (m : Lantern.Reference.Memory) (a : Args) (he : Entry m a) :
    Safe e a (footprint e m a) (stepBound m a) := by
  have nil : Safe e a [] 0 := ⟨by simp,rfl,by simp,by simp⟩
  have hb := he.bounds
  have hr := rootRange he
  have done (ok : Recent a) (good : Good a) (cap : need a ≤ a.room) : Safe e a (endLog e a) 4 := by
    have room : 24+8*a.count ≤ a.room := cap
    exact ((((nil.skip 62).skip 61).io 60 true (a.out+16) 8 (fun j hj => (by refine ⟨⟨ok,cap,good⟩,?_⟩;rw [← BitVec.ofNat_add];unfold Within;rw [BitVec.toNat_ofNat,Nat.mod_eq_of_lt (by omega)];omega))).io 59 true (a.out+8) 8 (fun j hj => (by refine ⟨⟨ok,cap,good⟩,?_⟩;rw [← BitVec.ofNat_add];unfold Within;rw [BitVec.toNat_ofNat,Nat.mod_eq_of_lt (by omega)];omega)))
  have iter (ok : Recent a) (good : Good a) (cap : need a ≤ a.room) (n i : Nat) (ct : i+n = a.count) :
      Safe e a (loopLog e m a i n) (6+32*n) := by
    have room : a.out+24+8*a.count ≤ 2^64 := by unfold need at cap;omega
    induction n generalizing i with
    | zero =>
      have last := done ok good cap
      exact ((last.skip 34).skip 33)
    | succ n ih =>
      have hi : i < a.count := by omega
      have hc := he.range hi
      have hu := usedBound m a i
      have cellFit : cell a (used m a i)+8 ≤ 2^64 := by unfold cell;omega
      have tail := ih (i+1) (by omega)
      let l := loopLog e m a (i+1) n
      have adv : Safe e a (advanceLog e a i l) (6+32*n+4) := ((((tail.skip 58).skip 57).skip 56).io 55 false (cursor a i) 8 (fun j hj => (by left;rw [← BitVec.ofNat_add];unfold Within;rw [BitVec.toNat_ofNat,Nat.mod_eq_of_lt (by omega)];omega)))
      have emit : Safe e a (putLog e m a i l) (6+32*n+7) := (((adv.skip 54).io 53 true (cell a (used m a i)) 8 (fun j hj => (by apply writableCell (m := m) ok good cap hi;rw [← BitVec.ofNat_add];unfold Within;rw [BitVec.toNat_ofNat,Nat.mod_eq_of_lt (by omega)];omega))).skip 52)
      have t3 : Safe e a (test3Log e m a i l) (6+32*n+11) := by
        unfold test3Log
        split
        · exact ((((emit.skip 51).skip 50).io 49 false (rootAt a+24) 8 (fun j hj => (by left;rw [← BitVec.ofNat_add];unfold Within;rw [BitVec.toNat_ofNat,Nat.mod_eq_of_lt (by omega)];omega))).io 48 false (cursor a i+144) 8 (fun j hj => (by left;rw [← BitVec.ofNat_add];unfold Within;rw [BitVec.toNat_ofNat,Nat.mod_eq_of_lt (by omega)];omega))).raise (by omega)
        · exact ((((adv.skip 51).skip 50).io 49 false (rootAt a+24) 8 (fun j hj => (by left;rw [← BitVec.ofNat_add];unfold Within;rw [BitVec.toNat_ofNat,Nat.mod_eq_of_lt (by omega)];omega))).io 48 false (cursor a i+144) 8 (fun j hj => (by left;rw [← BitVec.ofNat_add];unfold Within;rw [BitVec.toNat_ofNat,Nat.mod_eq_of_lt (by omega)];omega))).raise (by omega)
      have t2 : Safe e a (test2Log e m a i l) (6+32*n+15) := by
        unfold test2Log
        split
        · exact ((((t3.skip 47).skip 46).io 45 false (rootAt a+16) 8 (fun j hj => (by left;rw [← BitVec.ofNat_add];unfold Within;rw [BitVec.toNat_ofNat,Nat.mod_eq_of_lt (by omega)];omega))).io 44 false (cursor a i+136) 8 (fun j hj => (by left;rw [← BitVec.ofNat_add];unfold Within;rw [BitVec.toNat_ofNat,Nat.mod_eq_of_lt (by omega)];omega))).raise (by omega)
        · exact ((((adv.skip 47).skip 46).io 45 false (rootAt a+16) 8 (fun j hj => (by left;rw [← BitVec.ofNat_add];unfold Within;rw [BitVec.toNat_ofNat,Nat.mod_eq_of_lt (by omega)];omega))).io 44 false (cursor a i+136) 8 (fun j hj => (by left;rw [← BitVec.ofNat_add];unfold Within;rw [BitVec.toNat_ofNat,Nat.mod_eq_of_lt (by omega)];omega))).raise (by omega)
      have t1 : Safe e a (test1Log e m a i l) (6+32*n+19) := by
        unfold test1Log
        split
        · exact ((((t2.skip 43).skip 42).io 41 false (rootAt a+8) 8 (fun j hj => (by left;rw [← BitVec.ofNat_add];unfold Within;rw [BitVec.toNat_ofNat,Nat.mod_eq_of_lt (by omega)];omega))).io 40 false (cursor a i+128) 8 (fun j hj => (by left;rw [← BitVec.ofNat_add];unfold Within;rw [BitVec.toNat_ofNat,Nat.mod_eq_of_lt (by omega)];omega))).raise (by omega)
        · exact ((((adv.skip 43).skip 42).io 41 false (rootAt a+8) 8 (fun j hj => (by left;rw [← BitVec.ofNat_add];unfold Within;rw [BitVec.toNat_ofNat,Nat.mod_eq_of_lt (by omega)];omega))).io 40 false (cursor a i+128) 8 (fun j hj => (by left;rw [← BitVec.ofNat_add];unfold Within;rw [BitVec.toNat_ofNat,Nat.mod_eq_of_lt (by omega)];omega))).raise (by omega)
      have t0 : Safe e a (test0Log e m a i l) (6+32*n+23) := by
        unfold test0Log
        split
        · exact ((((t1.skip 39).skip 38).io 37 false (rootAt a+0) 8 (fun j hj => (by left;rw [← BitVec.ofNat_add];unfold Within;rw [BitVec.toNat_ofNat,Nat.mod_eq_of_lt (by omega)];omega))).io 36 false (cursor a i+120) 8 (fun j hj => (by left;rw [← BitVec.ofNat_add];unfold Within;rw [BitVec.toNat_ofNat,Nat.mod_eq_of_lt (by omega)];omega))).raise (by omega)
        · exact ((((adv.skip 39).skip 38).io 37 false (rootAt a+0) 8 (fun j hj => (by left;rw [← BitVec.ofNat_add];unfold Within;rw [BitVec.toNat_ofNat,Nat.mod_eq_of_lt (by omega)];omega))).io 36 false (cursor a i+120) 8 (fun j hj => (by left;rw [← BitVec.ofNat_add];unfold Within;rw [BitVec.toNat_ofNat,Nat.mod_eq_of_lt (by omega)];omega))).raise (by omega)
      exact (((t0.skip 35).skip 34).skip 33).raise (by omega)
  have sel (ok : Recent a) : Safe e a (selectedLog e m a) (27+32*a.count) := by
    unfold selectedLog lookupLog
    split
    · exact ((((((((nil.skip 70).skip 69).skip 17).skip 16).io 15 false (a.out) 8 (fun j hj => (by right;right;rw [← BitVec.ofNat_add];unfold Within;rw [BitVec.toNat_ofNat,Nat.mod_eq_of_lt (by omega)];omega))).skip 14).skip 13).io 12 false (headAt a+8) 8 (fun j hj => (by left;rw [← BitVec.ofNat_add];unfold Within;rw [BitVec.toNat_ofNat,Nat.mod_eq_of_lt (by omega)];omega))).raise (by omega)
    · next enough =>
      have cap : need a ≤ a.room := by omega
      split
      · next hz =>
        have tail := done ok (.inl hz) cap
        exact ((((((((tail.skip 19).skip 18).skip 17).skip 16).io 15 false (a.out) 8 (fun j hj => (by right;right;rw [← BitVec.ofNat_add];unfold Within;rw [BitVec.toNat_ofNat,Nat.mod_eq_of_lt (by omega)];omega))).skip 14).skip 13).io 12 false (headAt a+8) 8 (fun j hj => (by left;rw [← BitVec.ofNat_add];unfold Within;rw [BitVec.toNat_ofNat,Nat.mod_eq_of_lt (by omega)];omega))).raise (by omega)
      · split
        · next early =>
          split
          · next small =>
            have tail := iter ok (.inr ⟨early,small⟩) cap a.count 0 (by omega)
            exact (((((((((((((((((((((tail.skip 32).io 31 false (headAt a) 8 (fun j hj => (by left;rw [← BitVec.ofNat_add];unfold Within;rw [BitVec.toNat_ofNat,Nat.mod_eq_of_lt (by omega)];omega))).skip 30).skip 29).skip 28).skip 27).skip 26).skip 25).skip 24).skip 23).skip 22).io 21 false (a.state+48) 8 (fun j hj => (by left;rw [← BitVec.ofNat_add];unfold Within;rw [BitVec.toNat_ofNat,Nat.mod_eq_of_lt (by omega)];omega))).skip 20).skip 19).skip 18).skip 17).skip 16).io 15 false (a.out) 8 (fun j hj => (by right;right;rw [← BitVec.ofNat_add];unfold Within;rw [BitVec.toNat_ofNat,Nat.mod_eq_of_lt (by omega)];omega))).skip 14).skip 13).io 12 false (headAt a+8) 8 (fun j hj => (by left;rw [← BitVec.ofNat_add];unfold Within;rw [BitVec.toNat_ofNat,Nat.mod_eq_of_lt (by omega)];omega))).raise (by omega)
          · exact ((((((((((((((((((nil.skip 66).skip 65).skip 27).skip 26).skip 25).skip 24).skip 23).skip 22).io 21 false (a.state+48) 8 (fun j hj => (by left;rw [← BitVec.ofNat_add];unfold Within;rw [BitVec.toNat_ofNat,Nat.mod_eq_of_lt (by omega)];omega))).skip 20).skip 19).skip 18).skip 17).skip 16).io 15 false (a.out) 8 (fun j hj => (by right;right;rw [← BitVec.ofNat_add];unfold Within;rw [BitVec.toNat_ofNat,Nat.mod_eq_of_lt (by omega)];omega))).skip 14).skip 13).io 12 false (headAt a+8) 8 (fun j hj => (by left;rw [← BitVec.ofNat_add];unfold Within;rw [BitVec.toNat_ofNat,Nat.mod_eq_of_lt (by omega)];omega))).raise (by omega)
        · exact ((((((((((((((nil.skip 64).skip 63).skip 23).skip 22).io 21 false (a.state+48) 8 (fun j hj => (by left;rw [← BitVec.ofNat_add];unfold Within;rw [BitVec.toNat_ofNat,Nat.mod_eq_of_lt (by omega)];omega))).skip 20).skip 19).skip 18).skip 17).skip 16).io 15 false (a.out) 8 (fun j hj => (by right;right;rw [← BitVec.ofNat_add];unfold Within;rw [BitVec.toNat_ofNat,Nat.mod_eq_of_lt (by omega)];omega))).skip 14).skip 13).io 12 false (headAt a+8) 8 (fun j hj => (by left;rw [← BitVec.ofNat_add];unfold Within;rw [BitVec.toNat_ofNat,Nat.mod_eq_of_lt (by omega)];omega))).raise (by omega)
  unfold footprint olderLog invalidLog stepBound
  split
  · next now =>
    have tail := sel (.inr now)
    exact (((((((tail.skip 6).skip 5).skip 4).skip 3).io 2 false (a.epoch) 8 (fun j hj => (by right;left;rw [← BitVec.ofNat_add];unfold Within;rw [BitVec.toNat_ofNat,Nat.mod_eq_of_lt (by omega)];omega))).skip 1).io 0 false (a.state+48) 8 (fun j hj => (by left;rw [← BitVec.ofNat_add];unfold Within;rw [BitVec.toNat_ofNat,Nat.mod_eq_of_lt (by omega)];omega))).raise (by omega)
  · split
    · exact ((((((((((nil.skip 68).skip 67).skip 7).skip 6).skip 5).skip 4).skip 3).io 2 false (a.epoch) 8 (fun j hj => (by right;left;rw [← BitVec.ofNat_add];unfold Within;rw [BitVec.toNat_ofNat,Nat.mod_eq_of_lt (by omega)];omega))).skip 1).io 0 false (a.state+48) 8 (fun j hj => (by left;rw [← BitVec.ofNat_add];unfold Within;rw [BitVec.toNat_ofNat,Nat.mod_eq_of_lt (by omega)];omega))).raise (by omega)
    · split
      · next old =>
        have tail := sel (.inl old)
        exact ((((((((((((tail.skip 11).skip 10).skip 9).skip 8).skip 7).skip 6).skip 5).skip 4).skip 3).io 2 false (a.epoch) 8 (fun j hj => (by right;left;rw [← BitVec.ofNat_add];unfold Within;rw [BitVec.toNat_ofNat,Nat.mod_eq_of_lt (by omega)];omega))).skip 1).io 0 false (a.state+48) 8 (fun j hj => (by left;rw [← BitVec.ofNat_add];unfold Within;rw [BitVec.toNat_ofNat,Nat.mod_eq_of_lt (by omega)];omega))).raise (by omega)
      · exact (((((((((((((nil.skip 68).skip 67).skip 10).skip 9).skip 8).skip 7).skip 6).skip 5).skip 4).skip 3).io 2 false (a.epoch) 8 (fun j hj => (by right;left;rw [← BitVec.ofNat_add];unfold Within;rw [BitVec.toNat_ofNat,Nat.mod_eq_of_lt (by omega)];omega))).skip 1).io 0 false (a.state+48) 8 (fun j hj => (by left;rw [← BitVec.ofNat_add];unfold Within;rw [BitVec.toNat_ofNat,Nat.mod_eq_of_lt (by omega)];omega))).raise (by omega)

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

private theorem sameLog {e₁ e₂ : Env} {m₁ m₂ : Lantern.Reference.Memory} {a : Args}
    (he : Entry m₁ a) (hp : SamePublic e₁ e₂)
    (hm : ∀ p, contract.readable m₁ a p → ¬contract.secret m₁ a p → m₁ p = m₂ p) :
    footprint e₁ m₁ a = footprint e₂ m₂ a := by

  have eq : ∀ q, Within a.state a.extent q → m₁ q = m₂ q := fun q hq => hm q (.inl hq) (fun h => h)
  have loop (n i : Nat) (ct : i+n = a.count) : loopLog e₁ m₁ a i n = loopLog e₂ m₂ a i n := by
    induction n generalizing i with
    | zero => simp only [loopLog,endLog,quiet,writeLog,pcAt,hp.1,hp.2.2.2.2.2.1]
    | succ n ih =>
      have hi : i < a.count := by omega
      rw [loopLog,loopLog,ih (i+1) (by omega)]
      simp only [test0Log,test1Log,test2Log,test3Log,putLog,advanceLog,quiet,readLog,writeLog,pcAt,hp.1,hp.2.2.2.2.2.1,
        sameUsed he eq (Nat.le_of_lt hi),(sameInput he eq hi (by decide : 0 ≤ 24)).1,(sameInput he eq hi (by decide : 0 ≤ 24)).2,
        (sameInput he eq hi (by decide : 8 ≤ 24)).1,(sameInput he eq hi (by decide : 8 ≤ 24)).2,
        (sameInput he eq hi (by decide : 16 ≤ 24)).1,(sameInput he eq hi (by decide : 16 ≤ 24)).2,
        (sameInput he eq hi (by decide : 24 ≤ 24)).1,(sameInput he eq hi (by decide : 24 ≤ 24)).2]
  simp only [footprint,selectedLog,olderLog,invalidLog,lookupLog,endLog,loop a.count 0 (by omega),
    quiet,readLog,writeLog,pcAt,hp.1,hp.2.2.2.2.2.1]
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

abbrev ControlTrace := Lantern.Reference.GetMatchingTargetAttestations.ControlTrace machine controlExecution

theorem controlTrace : ControlTrace := by
  intro e₁ e₂ m₁ m₂ a f₁ f₂ pcs₁ pcs₂ he₁ he₂ ha₁ ha₂ hp hm ex₁ ex₂
  obtain ⟨_, hw₁, _⟩ := execution e₁ m₁ a he₁ ha₁
  obtain ⟨_, hw₂, _⟩ := execution e₂ m₂ a he₂ ha₂
  obtain ⟨t₁, hx₁, rfl⟩ := ex₁
  obtain ⟨t₂, hx₂, rfl⟩ := ex₂
  rw [(DWalk.unique hx₁ hw₁).2, (DWalk.unique hx₂ hw₂).2]
  exact congrArg (List.map Event.pc) (sameLog he₁ hp hm)

private def sampleArgs : Args := ⟨.minimal,0x2000000,0x2020000,0x2010000,0x8000,24,0,0,⟨#[],fun _ => 0⟩,⟨#[],fun _ => 0⟩⟩
private def sampleBase : Lantern.Reference.Address := 0x37b040
private def sampleProg : Program := .ofWords sampleBase (words .minimal).toList
private def sampleData (p : Lantern.Reference.Address) : BitVec 8 :=
  if p = 0x2000001 then 128 else
  if p = 0x2010000 then 24 else
  if p = 0x2010008 then 24 else
  0
private def sampleMem : Arm64.Memory := {
  cells := fun p => if sampleBase.toNat ≤ p.toNat ∧ p.toNat < sampleBase.toNat + 284 then
    some (some Perm.rx, (sampleProg).code[(p - sampleBase).toNat]!)
    else some (some Perm.rw, sampleData p)
}
private def sampleEnv : Env := {
  state := {
    pc := sampleBase
    sp := 0x3000000
    regs := ((RegFile.empty.write 0 (addr sampleArgs.state)).write 1 (addr sampleArgs.epoch)).write 2 (addr sampleArgs.out)
    mem := (sampleMem)
    status := .Running
  }
  prog := (sampleProg)
  base := sampleBase
  textBytes := 284
  calleeName := fun _ => ""
  mkEvent := event
  stackBytes := 0
  entryOffset := 0
}

private theorem sampleLoaded : (sampleProg).CodeLoaded (sampleMem) := by
  unfold Program.CodeLoaded
  refine ⟨by decide, by decide, ?_⟩
  intro i hi
  change i < 284 at hi
  have hp : (sampleBase + addr i).toNat = 0x37b040 + i := by
    rw [BitVec.toNat_add, BitVec.toNat_ofNat, show sampleBase.toNat = 0x37b040 from rfl,
      Nat.mod_eq_of_lt (by omega : i < 2 ^ 64), Nat.mod_eq_of_lt (by omega)]
  have hi' : (sampleBase + addr i - sampleBase).toNat = i := by
    rw [show sampleBase + addr i - sampleBase = addr i by bv_omega]
    rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]
  have hc : (sampleMem).cells (sampleBase + addr i) = some (some Perm.rx, (sampleProg).code[i]) := by
    simp only [sampleMem, hp, show sampleBase.toNat = 0x37b040 from rfl, hi']
    rw [ite_eq_left (by omega : 0x37b040 ≤ 0x37b040 + i ∧ 0x37b040 + i < 0x37b040 + 284),
      getElem!_pos (sampleProg).code i hi]
  change (sampleMem).read8 (sampleBase + addr i) = _ ∧ (sampleMem).perm (sampleBase + addr i) = some Perm.rx ∧
    (sampleMem).isLazyFree (sampleBase + addr i) = false
  simp [Arm64.Memory.read8, Arm64.Memory.perm, Arm64.Memory.isLazyFree, hc] <;> exact ⟨rfl, rfl⟩

private theorem samplePerm (q : Lantern.Reference.Address) (hq : 0x37b040 + 284 ≤ q.toNat) :
    (sampleMem).canRead q 1 = true ∧ (sampleMem).canWrite q 1 = true := by
  have hc : (sampleMem).cells q = some (some Perm.rw, sampleData q) := by
    change (if 0x37b040 ≤ q.toNat ∧ q.toNat < 0x37b040 + 284 then _ else _) = _
    rw [ite_eq_right (by omega : ¬(0x37b040 ≤ q.toNat ∧ q.toNat < 0x37b040 + 284))]
  simp only [Arm64.Memory.canRead, Arm64.Memory.canWrite, Arm64.Memory.allPerm, Arm64.Memory.allNoLazyFree,
    Arm64.Memory.perm, Arm64.Memory.isLazyFree, hc]
  exact ⟨rfl, rfl⟩

theorem nonVacuity : ∃ e m a, contract.entry m a ∧ (machine).admissible e m a := by
  have ent : Entry (sampleMem).read8 sampleArgs := by
    constructor
    all_goals try apply Lantern.Reference.GetMatchingSourceAttestations.Layout.mk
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
      have hw : Within 0x2010008 16 q := hq.2
      unfold Within at hw
      change 0x37b040 ≤ q.toNat ∧ q.toNat < 0x37b040 + 284 at h
      omega
    · intro q hq
      change 0x3000000 - 0 ≤ q.toNat ∧ q.toNat < 0x3000000 at hq
      omega
    · intro q hq
      change Within 0x2000000 0x8000 q ∨ Within 0x2020000 8 q ∨ Within 0x2010000 8 q at hq
      unfold Within at hq
      exact ((samplePerm) q (by omega)).1
    · intro q hq
      change Writable sampleArgs q at hq
      have hw : Within 0x2010008 16 q := hq.2
      unfold Within at hw
      exact (samplePerm) q (by omega)

end Lantern.Proofs.ARM64.lantern_get_matching_target_attestations

namespace Lantern.ARM64.lantern_get_matching_target_attestations

abbrev machine := Lantern.Proofs.ARM64.lantern_get_matching_target_attestations.machine
abbrev stepBound := Lantern.Proofs.ARM64.lantern_get_matching_target_attestations.stepBound

theorem equal : Lantern.Reference.GetMatchingTargetAttestations.spec.Equal .arm64 stepBound machine :=
  Lantern.Proofs.ARM64.lantern_get_matching_target_attestations.equal

theorem publicTrace : Lantern.Reference.GetMatchingTargetAttestations.spec.PublicTrace machine :=
  Lantern.Proofs.ARM64.lantern_get_matching_target_attestations.publicTrace

theorem nonVacuity : ∃ e m a, Lantern.Reference.GetMatchingTargetAttestations.spec.entry m a ∧ machine.admissible e m a :=
  Lantern.Proofs.ARM64.lantern_get_matching_target_attestations.nonVacuity

theorem controlTrace : Lantern.Proofs.ARM64.lantern_get_matching_target_attestations.ControlTrace :=
  Lantern.Proofs.ARM64.lantern_get_matching_target_attestations.controlTrace

end Lantern.ARM64.lantern_get_matching_target_attestations
