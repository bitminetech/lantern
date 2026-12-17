import LanternProofs.ARM64.lantern_seen_size.TailOps
import LanternProofs.ARM64.lantern_store_size.Execution
import LanternReference.GetMaxPayloadGasLimit
import LanternProofs.SwitchToCompoundingValidator
import LanternModels.ARM64.lantern_switch_to_compounding_validatorImage
import LanternProofs.ARM64.lantern_app_store_slot.Loop

namespace Lantern.Proofs.ARM64.lantern_switch_to_compounding_validator

open Arm64 Lantern.Contract Lantern.Models Lantern.Models.ARM64
open Lantern.Reference Lantern.Reference.SwitchToCompoundingValidator
open Lantern.Proofs.ARM64.Contract Lantern.Proofs.ARM64.Helpers Lantern.Proofs.ARM64.Helpers.Mem
open Lantern.Proofs.ARM64.lantern_app_store_slot
  (r get put load movZ regOp retInst event loadStep movZStep immOp subResult cmpStep subC subZ addRegStep subRegStep retStep
    getPutSame getPutOther getNext getPc pcAt advancePcAt pcForward)

set_option linter.unusedSimpArgs false
set_option maxHeartbeats 550000
set_option maxRecDepth 6144

private abbrev contract := spec

abbrev stepBound (_ : Lantern.Reference.Memory) (_ : Args) := 74

def words (p : Shape) := match p with
  | .mainnetE => lantern_switch_to_compounding_validator.words0
  | .mainnetG => lantern_switch_to_compounding_validator.words1
  | .minimalE => lantern_switch_to_compounding_validator.words2
  | .minimalG => lantern_switch_to_compounding_validator.words3

def lengthOf (_ : Shape) := 73

private abbrev field (dst base : Nat) (off : BitVec 64) : Instr :=
  .ldr .W64 .X64 false (r dst) (.Offset (r base) off)

private abbrev publish (src : Reg) (base : Nat) (off : BitVec 64) : Instr :=
  .str .X64 src (.Offset (r base) off)
private abbrev high (dst n : Nat) : Instr :=
  .addSubImm .W64 .ADD (r dst) (r 0) (BitVec.ofNat 12 (n/4096)) true

def instruction (p : Shape) : Nat → Instr
  | 0 => field 1 1 0
  | 1 => high 13 (balRef p)
  | 2 => field 8 13 (addr (balRef p%4096))
  | 3 => regOp .ADD (r 8) (r 0) (r 8)
  | 4 => .addSubShift .W64 .ADD (r 8) (r 8) (r 1) .LSL 3
  | 5 => field 11 8 0
  | 6 => movZ 12 0x4000
  | 7 => .moveWide .W64 .MOVK (r 12) 0x7359 16
  | 8 => .moveWide .W64 .MOVK (r 12) 7 32
  | 9 => high 14 (head p)
  | 10 => field 5 14 (addr (head p%4096))
  | 11 => field 9 14 (addr (head p%4096+8))
  | 12 => field 6 14 (addr (head p%4096+16))
  | 13 => .bitfield .W64 .UBFM (r 7) (r 9) p.bits 63
  | 14 => .cbz .W64 true (r 7) 24
  | 15 => movZ 7 192
  | 16 => .dataProc3 .W64 .MADD (r 5) (r 9) (r 7) (r 5)
  | 17 => regOp .SUB (r 6) (r 6) (r 5)
  | 18 => regOp .SUBS .xzr (r 6) (r 7)
  | 19 => .bCond .CS 12
  | 20 => movZ 0 1
  | 21 => retInst
  | 22 => field 2 13 (addr (balRef p%4096-16))
  | 23 => regOp .ADD (r 2) (r 0) (r 2)
  | 24 => .addSubShift .W64 .ADD (r 2) (r 2) (r 1) .LSL 7
  | 25 => movZ 10 2
  | 26 => .str .B8 (r 10) (.Offset (r 2) 48)
  | 27 => regOp .SUBS .xzr (r 11) (r 12)
  | 28 => .bCond .HI 12
  | 29 => movZ 0 0
  | 30 => retInst
  | 31 => immOp .ADD 9 9 1
  | 32 => publish (r 9) 14 (addr (head p%4096+8))
  | 33 => publish (r 12) 8 0
  | 34 => regOp .SUB (r 11) (r 11) (r 12)
  | 35 => regOp .ADD (r 5) (r 0) (r 5)
  | 36 => field 10 2 0
  | 37 => publish (r 10) 5 0
  | 38 => field 10 2 8
  | 39 => publish (r 10) 5 8
  | 40 => field 10 2 16
  | 41 => publish (r 10) 5 16
  | 42 => field 10 2 24
  | 43 => publish (r 10) 5 24
  | 44 => field 10 2 32
  | 45 => publish (r 10) 5 32
  | 46 => field 10 2 40
  | 47 => publish (r 10) 5 40
  | 48 => field 10 2 48
  | 49 => publish (r 10) 5 48
  | 50 => field 10 2 56
  | 51 => publish (r 10) 5 56
  | 52 => field 10 2 64
  | 53 => publish (r 10) 5 64
  | 54 => field 10 2 72
  | 55 => publish (r 10) 5 72
  | 56 => publish (r 11) 5 80
  | 57 => movZ 10 192
  | 58 => publish (r 10) 5 88
  | 59 => publish .xzr 5 96
  | 60 => publish .xzr 5 104
  | 61 => publish .xzr 5 112
  | 62 => publish .xzr 5 120
  | 63 => publish .xzr 5 128
  | 64 => publish .xzr 5 136
  | 65 => publish .xzr 5 144
  | 66 => publish .xzr 5 152
  | 67 => publish .xzr 5 160
  | 68 => publish .xzr 5 168
  | 69 => publish .xzr 5 176
  | 70 => publish .xzr 5 184
  | 71 => movZ 0 0
  | 72 => retInst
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
private theorem finish29 {e : Env} {a : Args} {m : Lantern.Reference.Memory}
    (ha : admitted e m a) (b : State) (h : Ready e a 29 b)
    (ok : Post m a 0 b.mem.read8) : Runs e m a b [quiet e 29, quiet e 30] := by
  have pc := h.pc
  have loaded : e.prog.CodeLoaded b.mem := h.mem.loaded
  let d := (put b 0 0).advancePC
  let f := d.setPC (ret e)
  have pd : d.pc = pcAt e 30 := advancePcAt (s := put b 0 0) pc
  have saved (k : Nat) (lo : 18 ≤ k) (up : k ≤ 30) : get d k = get e.state k := by
    have same : get b k = get b k := rfl
    simp only [d,getNext,getPutOther _ _ _ _ (apartReg lo up (by decide : 0 < 18)),same]
    exact h.saved k lo up
  have last : e.prog.evalInst retInst d = f := by
    rw [retStep,saved 30 (by decide) (by decide)]
    rfl
  have fetched := fetch (s := d) (i := ⟨30,by cases (shape a) <;> decide⟩) ha.1 loaded pd
  rw [show instruction (shape a) 30 = retInst by cases (shape a) <;> rfl] at fetched
  have done := DWalk.last (s := d) (prog := e.prog) (mkEv := e.mkEvent) h.running
    fetched (by rfl) (by rw [last]; exact h.running)
  have obs : e.mkEvent retInst d = quiet e 30 := by
    rw [ha.1.mkEvent]
    exact Event.mk.injEq .. |>.mpr ⟨pd,h.sp,rfl,rfl⟩
  rw [last,obs] at done

  have third : Fragment e b d (quiet e 29) :=
    single ha.1 loaded h.running pc (by cases (shape a) <;> decide) (movZ 0 0)
      (by cases (shape a) <;> rfl) rfl rfl
      (movZStep e.prog b 0 0) (Event.mk.injEq .. |>.mpr ⟨pc,h.sp,rfl,rfl⟩)
  refine ⟨f,third _ _ done,⟨⟨⟨rfl,h.sp,?_,?_⟩,h.fp⟩,h.running,?_,?_⟩,?_⟩
  · intro j lo up
    exact saved j (by omega) (by omega)
  · exact saved 18 (by decide) (by decide)
  · exact h.mem.perm
  · exact h.mem.lazyOk
  · simp only [f,d,getPc,getNext,getPutSame _ 0 _ (by decide)]
    exact ok
private theorem finish20 {e : Env} {a : Args} {m : Lantern.Reference.Memory}
    (ha : admitted e m a) (b : State) (h : Ready e a 20 b)
    (ok : Post m a 1 b.mem.read8) : Runs e m a b [quiet e 20, quiet e 21] := by
  have pc := h.pc
  have loaded : e.prog.CodeLoaded b.mem := h.mem.loaded
  let d := (put b 0 1).advancePC
  let f := d.setPC (ret e)
  have pd : d.pc = pcAt e 21 := advancePcAt (s := put b 0 1) pc
  have saved (k : Nat) (lo : 18 ≤ k) (up : k ≤ 30) : get d k = get e.state k := by
    have same : get b k = get b k := rfl
    simp only [d,getNext,getPutOther _ _ _ _ (apartReg lo up (by decide : 0 < 18)),same]
    exact h.saved k lo up
  have last : e.prog.evalInst retInst d = f := by
    rw [retStep,saved 30 (by decide) (by decide)]
    rfl
  have fetched := fetch (s := d) (i := ⟨21,by cases (shape a) <;> decide⟩) ha.1 loaded pd
  rw [show instruction (shape a) 21 = retInst by cases (shape a) <;> rfl] at fetched
  have done := DWalk.last (s := d) (prog := e.prog) (mkEv := e.mkEvent) h.running
    fetched (by rfl) (by rw [last]; exact h.running)
  have obs : e.mkEvent retInst d = quiet e 21 := by
    rw [ha.1.mkEvent]
    exact Event.mk.injEq .. |>.mpr ⟨pd,h.sp,rfl,rfl⟩
  rw [last,obs] at done

  have third : Fragment e b d (quiet e 20) :=
    single ha.1 loaded h.running pc (by cases (shape a) <;> decide) (movZ 0 1)
      (by cases (shape a) <;> rfl) rfl rfl
      (movZStep e.prog b 0 1) (Event.mk.injEq .. |>.mpr ⟨pc,h.sp,rfl,rfl⟩)
  refine ⟨f,third _ _ done,⟨⟨⟨rfl,h.sp,?_,?_⟩,h.fp⟩,h.running,?_,?_⟩,?_⟩
  · intro j lo up
    exact saved j (by omega) (by omega)
  · exact saved 18 (by decide) (by decide)
  · exact h.mem.perm
  · exact h.mem.lazyOk
  · simp only [f,d,getPc,getNext,getPutSame _ 0 _ (by decide)]
    exact ok
private theorem finish71 {e : Env} {a : Args} {m : Lantern.Reference.Memory}
    (ha : admitted e m a) (b : State) (h : Ready e a 71 b)
    (ok : Post m a 0 b.mem.read8) : Runs e m a b [quiet e 71, quiet e 72] := by
  have pc := h.pc
  have loaded : e.prog.CodeLoaded b.mem := h.mem.loaded
  let d := (put b 0 0).advancePC
  let f := d.setPC (ret e)
  have pd : d.pc = pcAt e 72 := advancePcAt (s := put b 0 0) pc
  have saved (k : Nat) (lo : 18 ≤ k) (up : k ≤ 30) : get d k = get e.state k := by
    have same : get b k = get b k := rfl
    simp only [d,getNext,getPutOther _ _ _ _ (apartReg lo up (by decide : 0 < 18)),same]
    exact h.saved k lo up
  have last : e.prog.evalInst retInst d = f := by
    rw [retStep,saved 30 (by decide) (by decide)]
    rfl
  have fetched := fetch (s := d) (i := ⟨72,by cases (shape a) <;> decide⟩) ha.1 loaded pd
  rw [show instruction (shape a) 72 = retInst by cases (shape a) <;> rfl] at fetched
  have done := DWalk.last (s := d) (prog := e.prog) (mkEv := e.mkEvent) h.running
    fetched (by rfl) (by rw [last]; exact h.running)
  have obs : e.mkEvent retInst d = quiet e 72 := by
    rw [ha.1.mkEvent]
    exact Event.mk.injEq .. |>.mpr ⟨pd,h.sp,rfl,rfl⟩
  rw [last,obs] at done

  have third : Fragment e b d (quiet e 71) :=
    single ha.1 loaded h.running pc (by cases (shape a) <;> decide) (movZ 0 0)
      (by cases (shape a) <;> rfl) rfl rfl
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
theorem codeAfterByte {e : Env} {p : Shape} (h : Image e p) {mem : Arm64.Memory} {out : Nat}
    (hf : Fits out 1) (v : BitVec 8) (apart : ∀ p, Within out 1 p → ¬image e p)
    (hc : e.prog.CodeLoaded mem) : e.prog.CodeLoaded (mem.write8 (addr out) v) := by
  rw [Program.CodeLoaded] at hc ⊢
  obtain ⟨hal, hfit, hcells⟩ := hc
  refine ⟨hal, hfit, fun i hi => ?_⟩
  obtain ⟨hread, hp, hl⟩ := hcells i hi
  have hsize : e.prog.code.length = 4 * lengthOf p := by
    rw [h.prog, program, ofWords_code_length]
    cases p <;> decide
  have hbase : e.prog.base = e.base := by rw [h.prog, program]; rfl
  have hout : ¬Within out 1 (e.prog.base + addr i) := fun hw => by
    apply apart _ hw
    rw [hbase, hsize] at hfit
    have hi' : i < 4 * lengthOf p := hsize ▸ hi
    unfold image Within
    rw [h.size, hbase, BitVec.toNat_add, BitVec.toNat_ofNat,
      Nat.mod_eq_of_lt (by omega : i < 2 ^ 64), Nat.mod_eq_of_lt (by omega)]
    omega
  refine ⟨?_, ?_, ?_⟩
  · rwa [read8_write8_ne _ v (by intro eq;apply hout;rw [eq];exact addrIn (x:=out) (n:=1) (i:=0) hf (by decide))]
  · rwa [perm_write8]
  · exact isLazyFree_write8_false _ _ _ _ hl
def octetLog (e : Env) (i : Nat) (w : Bool) (p : Nat) : Event :=
  ⟨pcAt e i,e.state.sp,[⟨w,addr p,1⟩],none⟩
private theorem writeOctet (p : Program) (s : State)
    (hc : s.mem.canWrite (get s 2 + 48) 1 = true) :
    p.evalInst (.str .B8 (r 10) (.Offset (r 2) 48)) s =
      (s.setMem (s.mem.write8 (get s 2 + 48) ((get s 10).setWidth 8))).advancePC := by
  change s.mem.canWrite (s.readReg64 (.gpr 2#5) + 48#64) 1 = true at hc
  simp [Program.evalInst,execInstWithSvc,execStr,checkAddrSPAligned,checkRegSPAligned,
    evalAddrMode,AddrMode.baseReg,MemWidth.bytes,Memory.writeSized,argReg,hc] <;> rfl
def padLog (e : Env) (a : Args) := writeLog e 56 (dst a+8*10) :: quiet e 57 :: writeLog e 58 (dst a+8*11) :: writeLog e 59 (dst a+8*12) :: writeLog e 60 (dst a+8*13) :: writeLog e 61 (dst a+8*14) :: writeLog e 62 (dst a+8*15) :: writeLog e 63 (dst a+8*16) :: writeLog e 64 (dst a+8*17) :: writeLog e 65 (dst a+8*18) :: writeLog e 66 (dst a+8*19) :: writeLog e 67 (dst a+8*20) :: writeLog e 68 (dst a+8*21) :: writeLog e 69 (dst a+8*22) :: writeLog e 70 (dst a+8*23) :: quiet e 71 :: quiet e 72 :: []
def copyLog (e : Env) (a : Args) := readLog e 36 (src a + 8*0) :: writeLog e 37 (dst a + 8*0) :: readLog e 38 (src a + 8*1) :: writeLog e 39 (dst a + 8*1) :: readLog e 40 (src a + 8*2) :: writeLog e 41 (dst a + 8*2) :: readLog e 42 (src a + 8*3) :: writeLog e 43 (dst a + 8*3) :: readLog e 44 (src a + 8*4) :: writeLog e 45 (dst a + 8*4) :: readLog e 46 (src a + 8*5) :: writeLog e 47 (dst a + 8*5) :: readLog e 48 (src a + 8*6) :: writeLog e 49 (dst a + 8*6) :: readLog e 50 (src a + 8*7) :: writeLog e 51 (dst a + 8*7) :: readLog e 52 (src a + 8*8) :: writeLog e 53 (dst a + 8*8) :: readLog e 54 (src a + 8*9) :: writeLog e 55 (dst a + 8*9) :: padLog e a
def commitLog (e : Env) (a : Args) := quiet e 31 :: writeLog e 32 (base a+8) :: writeLog e 33 (cell a) :: quiet e 34 :: quiet e 35 :: copyLog e a
def prefixLog (e : Env) (a : Args) := readLog e 22 (valRef a) :: quiet e 23 :: quiet e 24 :: quiet e 25 :: octetLog e 26 true (credential a) :: quiet e 27 :: quiet e 28 ::
  (if threshold < a.balance then commitLog e a else [quiet e 29,quiet e 30])
def roomLog (e : Env) (a : Args) := quiet e 15 :: quiet e 16 :: quiet e 17 :: quiet e 18 :: quiet e 19 ::
  (if 192 ≤ room a then prefixLog e a else [quiet e 20,quiet e 21])
def capLog (e : Env) (a : Args) := quiet e 9 :: readLog e 10 (base a) :: readLog e 11 (base a+8) :: readLog e 12 (base a+16) :: quiet e 13 :: quiet e 14 ::
  (if a.count >>> (shape a).bits = 0 then roomLog e a else [quiet e 20,quiet e 21])
def footprint (e : Env) (_ : Lantern.Reference.Memory) (a : Args) := readLog e 0 (a.index) :: quiet e 1 :: readLog e 2 (header a) :: quiet e 3 :: quiet e 4 :: readLog e 5 (cell a) :: quiet e 6 :: quiet e 7 :: quiet e 8 :: capLog e a

private theorem pad {e : Env} {a : Args} {m : Lantern.Reference.Memory}
    (he : Entry m a) (ha : admitted e m a) (s56 : State) (H56 : Ready e a 56 s56)
    (x5 : get s56 5 = addr (dst a))
    (x11 : get s56 11 = addr (a.balance-threshold))
    (ok : Good a) (pref : Filled m a 10 s56.mem.read8) :
    Runs e m a s56 (padLog e a) := by
  have hb := he.bounds
  have hd := he.space ok
  obtain ⟨s57,step56,H57,w56,keep56⟩ := storeNext ha (s := s56) H56 (r 11) 5 80
    (dst a+8*10) (a.balance-threshold) (by cases (shape a) <;> decide) rfl (by rw [x5,← BitVec.ofNat_add] <;> rfl)
    x11 (by omega) (by unfold Fits;omega)
    (fun _ q => allowData ok (i := 10) (by decide) q)
  have p11 : Filled m a 11 s57.mem.read8 := by
    apply pref.next (switchEntry he) ok (by decide)
    rw [show word (switched m a) a 10 = (a.balance-threshold) by simp [word]]
    exact w56
  let s58 := (put s57 10 (addr (192))).advancePC
  obtain ⟨step57,H58⟩ := logicalStep ha (s := s57) H57 10 (addr (192))
    (by decide) (by cases (shape a) <;> decide) (movZ 10 192) rfl (by rw [movZStep];rfl)
    (Event.mk.injEq .. |>.mpr ⟨H57.pc,H57.sp,rfl,rfl⟩) rfl rfl
  obtain ⟨s59,step58,H59,w58,keep58⟩ := storeNext ha (s := s58) H58 (r 10) 5 88
    (dst a+8*11) 192 (by cases (shape a) <;> decide) rfl (by rw [show get s58 5 = get s57 5 from rfl,keep56,x5,← BitVec.ofNat_add] <;> rfl)
    rfl (by decide) (by unfold Fits;omega)
    (fun _ q => allowData ok (i := 11) (by decide) q)
  have p12 : Filled m a 12 s59.mem.read8 := by
    apply p11.next (switchEntry he) ok (by decide)
    rw [show word (switched m a) a 11 = 192 by simp [word]]
    exact w58
  obtain ⟨s60,step59,H60,w59,keep59⟩ := storeNext ha (s := s59) H59 .xzr 5 96
    (dst a+8*12) 0 (by cases (shape a) <;> decide) rfl (by rw [keep58,show get s58 5 = get s57 5 from rfl,keep56,x5,← BitVec.ofNat_add] <;> rfl)
    rfl (by decide) (by unfold Fits;omega)
    (fun _ q => allowData ok (i := 12) (by decide) q)
  have p13 : Filled m a 13 s60.mem.read8 := by
    apply p12.next (switchEntry he) ok (by decide)
    rw [show word (switched m a) a 12 = 0 by simp [word]]
    exact w59
  obtain ⟨s61,step60,H61,w60,keep60⟩ := storeNext ha (s := s60) H60 .xzr 5 104
    (dst a+8*13) 0 (by cases (shape a) <;> decide) rfl (by rw [keep59,keep58,show get s58 5 = get s57 5 from rfl,keep56,x5,← BitVec.ofNat_add] <;> rfl)
    rfl (by decide) (by unfold Fits;omega)
    (fun _ q => allowData ok (i := 13) (by decide) q)
  have p14 : Filled m a 14 s61.mem.read8 := by
    apply p13.next (switchEntry he) ok (by decide)
    rw [show word (switched m a) a 13 = 0 by simp [word]]
    exact w60
  obtain ⟨s62,step61,H62,w61,keep61⟩ := storeNext ha (s := s61) H61 .xzr 5 112
    (dst a+8*14) 0 (by cases (shape a) <;> decide) rfl (by rw [keep60,keep59,keep58,show get s58 5 = get s57 5 from rfl,keep56,x5,← BitVec.ofNat_add] <;> rfl)
    rfl (by decide) (by unfold Fits;omega)
    (fun _ q => allowData ok (i := 14) (by decide) q)
  have p15 : Filled m a 15 s62.mem.read8 := by
    apply p14.next (switchEntry he) ok (by decide)
    rw [show word (switched m a) a 14 = 0 by simp [word]]
    exact w61
  obtain ⟨s63,step62,H63,w62,keep62⟩ := storeNext ha (s := s62) H62 .xzr 5 120
    (dst a+8*15) 0 (by cases (shape a) <;> decide) rfl (by rw [keep61,keep60,keep59,keep58,show get s58 5 = get s57 5 from rfl,keep56,x5,← BitVec.ofNat_add] <;> rfl)
    rfl (by decide) (by unfold Fits;omega)
    (fun _ q => allowData ok (i := 15) (by decide) q)
  have p16 : Filled m a 16 s63.mem.read8 := by
    apply p15.next (switchEntry he) ok (by decide)
    rw [show word (switched m a) a 15 = 0 by simp [word]]
    exact w62
  obtain ⟨s64,step63,H64,w63,keep63⟩ := storeNext ha (s := s63) H63 .xzr 5 128
    (dst a+8*16) 0 (by cases (shape a) <;> decide) rfl (by rw [keep62,keep61,keep60,keep59,keep58,show get s58 5 = get s57 5 from rfl,keep56,x5,← BitVec.ofNat_add] <;> rfl)
    rfl (by decide) (by unfold Fits;omega)
    (fun _ q => allowData ok (i := 16) (by decide) q)
  have p17 : Filled m a 17 s64.mem.read8 := by
    apply p16.next (switchEntry he) ok (by decide)
    rw [show word (switched m a) a 16 = 0 by simp [word]]
    exact w63
  obtain ⟨s65,step64,H65,w64,keep64⟩ := storeNext ha (s := s64) H64 .xzr 5 136
    (dst a+8*17) 0 (by cases (shape a) <;> decide) rfl (by rw [keep63,keep62,keep61,keep60,keep59,keep58,show get s58 5 = get s57 5 from rfl,keep56,x5,← BitVec.ofNat_add] <;> rfl)
    rfl (by decide) (by unfold Fits;omega)
    (fun _ q => allowData ok (i := 17) (by decide) q)
  have p18 : Filled m a 18 s65.mem.read8 := by
    apply p17.next (switchEntry he) ok (by decide)
    rw [show word (switched m a) a 17 = 0 by simp [word]]
    exact w64
  obtain ⟨s66,step65,H66,w65,keep65⟩ := storeNext ha (s := s65) H65 .xzr 5 144
    (dst a+8*18) 0 (by cases (shape a) <;> decide) rfl (by rw [keep64,keep63,keep62,keep61,keep60,keep59,keep58,show get s58 5 = get s57 5 from rfl,keep56,x5,← BitVec.ofNat_add] <;> rfl)
    rfl (by decide) (by unfold Fits;omega)
    (fun _ q => allowData ok (i := 18) (by decide) q)
  have p19 : Filled m a 19 s66.mem.read8 := by
    apply p18.next (switchEntry he) ok (by decide)
    rw [show word (switched m a) a 18 = 0 by simp [word]]
    exact w65
  obtain ⟨s67,step66,H67,w66,keep66⟩ := storeNext ha (s := s66) H66 .xzr 5 152
    (dst a+8*19) 0 (by cases (shape a) <;> decide) rfl (by rw [keep65,keep64,keep63,keep62,keep61,keep60,keep59,keep58,show get s58 5 = get s57 5 from rfl,keep56,x5,← BitVec.ofNat_add] <;> rfl)
    rfl (by decide) (by unfold Fits;omega)
    (fun _ q => allowData ok (i := 19) (by decide) q)
  have p20 : Filled m a 20 s67.mem.read8 := by
    apply p19.next (switchEntry he) ok (by decide)
    rw [show word (switched m a) a 19 = 0 by simp [word]]
    exact w66
  obtain ⟨s68,step67,H68,w67,keep67⟩ := storeNext ha (s := s67) H67 .xzr 5 160
    (dst a+8*20) 0 (by cases (shape a) <;> decide) rfl (by rw [keep66,keep65,keep64,keep63,keep62,keep61,keep60,keep59,keep58,show get s58 5 = get s57 5 from rfl,keep56,x5,← BitVec.ofNat_add] <;> rfl)
    rfl (by decide) (by unfold Fits;omega)
    (fun _ q => allowData ok (i := 20) (by decide) q)
  have p21 : Filled m a 21 s68.mem.read8 := by
    apply p20.next (switchEntry he) ok (by decide)
    rw [show word (switched m a) a 20 = 0 by simp [word]]
    exact w67
  obtain ⟨s69,step68,H69,w68,keep68⟩ := storeNext ha (s := s68) H68 .xzr 5 168
    (dst a+8*21) 0 (by cases (shape a) <;> decide) rfl (by rw [keep67,keep66,keep65,keep64,keep63,keep62,keep61,keep60,keep59,keep58,show get s58 5 = get s57 5 from rfl,keep56,x5,← BitVec.ofNat_add] <;> rfl)
    rfl (by decide) (by unfold Fits;omega)
    (fun _ q => allowData ok (i := 21) (by decide) q)
  have p22 : Filled m a 22 s69.mem.read8 := by
    apply p21.next (switchEntry he) ok (by decide)
    rw [show word (switched m a) a 21 = 0 by simp [word]]
    exact w68
  obtain ⟨s70,step69,H70,w69,keep69⟩ := storeNext ha (s := s69) H69 .xzr 5 176
    (dst a+8*22) 0 (by cases (shape a) <;> decide) rfl (by rw [keep68,keep67,keep66,keep65,keep64,keep63,keep62,keep61,keep60,keep59,keep58,show get s58 5 = get s57 5 from rfl,keep56,x5,← BitVec.ofNat_add] <;> rfl)
    rfl (by decide) (by unfold Fits;omega)
    (fun _ q => allowData ok (i := 22) (by decide) q)
  have p23 : Filled m a 23 s70.mem.read8 := by
    apply p22.next (switchEntry he) ok (by decide)
    rw [show word (switched m a) a 22 = 0 by simp [word]]
    exact w69
  obtain ⟨s71,step70,H71,w70,keep70⟩ := storeNext ha (s := s70) H70 .xzr 5 184
    (dst a+8*23) 0 (by cases (shape a) <;> decide) rfl (by rw [keep69,keep68,keep67,keep66,keep65,keep64,keep63,keep62,keep61,keep60,keep59,keep58,show get s58 5 = get s57 5 from rfl,keep56,x5,← BitVec.ofNat_add] <;> rfl)
    rfl (by decide) (by unfold Fits;omega)
    (fun _ q => allowData ok (i := 23) (by decide) q)
  have p24 : Filled m a 24 s71.mem.read8 := by
    apply p23.next (switchEntry he) ok (by decide)
    rw [show word (switched m a) a 23 = 0 by simp [word]]
    exact w70
  have rest := finish71 ha _ H71 (complete he ok p24)
  obtain ⟨f,walk,post⟩ := rest
  exact ⟨f,step56 _ _ (step57 _ _ (step58 _ _ (step59 _ _ (step60 _ _ (step61 _ _ (step62 _ _ (step63 _ _ (step64 _ _ (step65 _ _ (step66 _ _ (step67 _ _ (step68 _ _ (step69 _ _ (step70 _ _ (walk))))))))))))))),post⟩

private theorem copy {e : Env} {a : Args} {m : Lantern.Reference.Memory}
    (he : Entry m a) (ha : admitted e m a) (s36 : State) (H36 : Ready e a 36 s36)
    (x5 : get s36 5 = addr (dst a))
    (x2 : get s36 2 = addr (src a))
    (x11 : get s36 11 = addr (a.balance-threshold))
    (ok : Good a) (pref : Filled m a 0 s36.mem.read8) :
    Runs e m a s36 (copyLog e a) := by
  have hb := he.bounds
  have hd := he.space ok
  have p36 := x2
  have d36 := x5
  have e36 := x11
  obtain ⟨step36,H37⟩ := readStep ha (s := s36) H36 10 2 0 (src a + 8*0)
    (by decide) (by cases (shape a) <;> decide) rfl (by
      have loc : get s36 2 = addr (src a) := by exact p36
      rw [loc,← BitVec.ofNat_add] <;> rfl)
    (fun j hj => by left;unfold Within;rw [← BitVec.ofNat_add,BitVec.toNat_ofNat,Nat.mod_eq_of_lt (by omega)];omega)
  let s37 := (put s36 10 (addr (u64At s36.mem.read8 (src a + 8*0)))).advancePC
  obtain ⟨s38,step37,H38,w37,keep37⟩ := storeNext ha (s := s37) H37 (r 10) 5 0
    (dst a+8*0) (u64At s36.mem.read8 (src a+8*0)) (by cases (shape a) <;> decide) rfl (by
      have loc : get s37 5 = addr (dst a) := by simp (config := {decide := true}) only [s37, getNext, getPc, getPS, getPutOther, getPutSame, d36] <;> rfl
      rw [loc,← BitVec.ofNat_add] <;> rfl)
    rfl (QueueExcessActiveBalance.u64At_lt ..) (by unfold Fits;omega)
    (fun _ q => allowData ok (i := 0) (by decide) q)
  have c1 := pref.copy (switchEntry he) ok (by decide) w37
  have p38 : get s38 2 = addr (src a) := by rw [keep37];simp (config := {decide := true}) only [s37, getNext, getPc, getPS, getPutOther, getPutSame, p36] <;> rfl
  have d38 : get s38 5 = addr (dst a) := by rw [keep37];simp (config := {decide := true}) only [s37, getNext, getPc, getPS, getPutOther, getPutSame, d36] <;> rfl
  have e38 : get s38 11 = addr (a.balance-threshold) := by rw [keep37];simp (config := {decide := true}) only [s37, getNext, getPc, getPS, getPutOther, getPutSame, e36] <;> rfl
  obtain ⟨step38,H39⟩ := readStep ha (s := s38) H38 10 2 8 (src a + 8*1)
    (by decide) (by cases (shape a) <;> decide) rfl (by
      have loc : get s38 2 = addr (src a) := by exact p38
      rw [loc,← BitVec.ofNat_add] <;> rfl)
    (fun j hj => by left;unfold Within;rw [← BitVec.ofNat_add,BitVec.toNat_ofNat,Nat.mod_eq_of_lt (by omega)];omega)
  let s39 := (put s38 10 (addr (u64At s38.mem.read8 (src a + 8*1)))).advancePC
  obtain ⟨s40,step39,H40,w39,keep39⟩ := storeNext ha (s := s39) H39 (r 10) 5 8
    (dst a+8*1) (u64At s38.mem.read8 (src a+8*1)) (by cases (shape a) <;> decide) rfl (by
      have loc : get s39 5 = addr (dst a) := by simp (config := {decide := true}) only [s39, getNext, getPc, getPS, getPutOther, getPutSame, d38] <;> rfl
      rw [loc,← BitVec.ofNat_add] <;> rfl)
    rfl (QueueExcessActiveBalance.u64At_lt ..) (by unfold Fits;omega)
    (fun _ q => allowData ok (i := 1) (by decide) q)
  have c2 := c1.copy (switchEntry he) ok (by decide) w39
  have p40 : get s40 2 = addr (src a) := by rw [keep39];simp (config := {decide := true}) only [s39, getNext, getPc, getPS, getPutOther, getPutSame, p38] <;> rfl
  have d40 : get s40 5 = addr (dst a) := by rw [keep39];simp (config := {decide := true}) only [s39, getNext, getPc, getPS, getPutOther, getPutSame, d38] <;> rfl
  have e40 : get s40 11 = addr (a.balance-threshold) := by rw [keep39];simp (config := {decide := true}) only [s39, getNext, getPc, getPS, getPutOther, getPutSame, e38] <;> rfl
  obtain ⟨step40,H41⟩ := readStep ha (s := s40) H40 10 2 16 (src a + 8*2)
    (by decide) (by cases (shape a) <;> decide) rfl (by
      have loc : get s40 2 = addr (src a) := by exact p40
      rw [loc,← BitVec.ofNat_add] <;> rfl)
    (fun j hj => by left;unfold Within;rw [← BitVec.ofNat_add,BitVec.toNat_ofNat,Nat.mod_eq_of_lt (by omega)];omega)
  let s41 := (put s40 10 (addr (u64At s40.mem.read8 (src a + 8*2)))).advancePC
  obtain ⟨s42,step41,H42,w41,keep41⟩ := storeNext ha (s := s41) H41 (r 10) 5 16
    (dst a+8*2) (u64At s40.mem.read8 (src a+8*2)) (by cases (shape a) <;> decide) rfl (by
      have loc : get s41 5 = addr (dst a) := by simp (config := {decide := true}) only [s41, getNext, getPc, getPS, getPutOther, getPutSame, d40] <;> rfl
      rw [loc,← BitVec.ofNat_add] <;> rfl)
    rfl (QueueExcessActiveBalance.u64At_lt ..) (by unfold Fits;omega)
    (fun _ q => allowData ok (i := 2) (by decide) q)
  have c3 := c2.copy (switchEntry he) ok (by decide) w41
  have p42 : get s42 2 = addr (src a) := by rw [keep41];simp (config := {decide := true}) only [s41, getNext, getPc, getPS, getPutOther, getPutSame, p40] <;> rfl
  have d42 : get s42 5 = addr (dst a) := by rw [keep41];simp (config := {decide := true}) only [s41, getNext, getPc, getPS, getPutOther, getPutSame, d40] <;> rfl
  have e42 : get s42 11 = addr (a.balance-threshold) := by rw [keep41];simp (config := {decide := true}) only [s41, getNext, getPc, getPS, getPutOther, getPutSame, e40] <;> rfl
  obtain ⟨step42,H43⟩ := readStep ha (s := s42) H42 10 2 24 (src a + 8*3)
    (by decide) (by cases (shape a) <;> decide) rfl (by
      have loc : get s42 2 = addr (src a) := by exact p42
      rw [loc,← BitVec.ofNat_add] <;> rfl)
    (fun j hj => by left;unfold Within;rw [← BitVec.ofNat_add,BitVec.toNat_ofNat,Nat.mod_eq_of_lt (by omega)];omega)
  let s43 := (put s42 10 (addr (u64At s42.mem.read8 (src a + 8*3)))).advancePC
  obtain ⟨s44,step43,H44,w43,keep43⟩ := storeNext ha (s := s43) H43 (r 10) 5 24
    (dst a+8*3) (u64At s42.mem.read8 (src a+8*3)) (by cases (shape a) <;> decide) rfl (by
      have loc : get s43 5 = addr (dst a) := by simp (config := {decide := true}) only [s43, getNext, getPc, getPS, getPutOther, getPutSame, d42] <;> rfl
      rw [loc,← BitVec.ofNat_add] <;> rfl)
    rfl (QueueExcessActiveBalance.u64At_lt ..) (by unfold Fits;omega)
    (fun _ q => allowData ok (i := 3) (by decide) q)
  have c4 := c3.copy (switchEntry he) ok (by decide) w43
  have p44 : get s44 2 = addr (src a) := by rw [keep43];simp (config := {decide := true}) only [s43, getNext, getPc, getPS, getPutOther, getPutSame, p42] <;> rfl
  have d44 : get s44 5 = addr (dst a) := by rw [keep43];simp (config := {decide := true}) only [s43, getNext, getPc, getPS, getPutOther, getPutSame, d42] <;> rfl
  have e44 : get s44 11 = addr (a.balance-threshold) := by rw [keep43];simp (config := {decide := true}) only [s43, getNext, getPc, getPS, getPutOther, getPutSame, e42] <;> rfl
  obtain ⟨step44,H45⟩ := readStep ha (s := s44) H44 10 2 32 (src a + 8*4)
    (by decide) (by cases (shape a) <;> decide) rfl (by
      have loc : get s44 2 = addr (src a) := by exact p44
      rw [loc,← BitVec.ofNat_add] <;> rfl)
    (fun j hj => by left;unfold Within;rw [← BitVec.ofNat_add,BitVec.toNat_ofNat,Nat.mod_eq_of_lt (by omega)];omega)
  let s45 := (put s44 10 (addr (u64At s44.mem.read8 (src a + 8*4)))).advancePC
  obtain ⟨s46,step45,H46,w45,keep45⟩ := storeNext ha (s := s45) H45 (r 10) 5 32
    (dst a+8*4) (u64At s44.mem.read8 (src a+8*4)) (by cases (shape a) <;> decide) rfl (by
      have loc : get s45 5 = addr (dst a) := by simp (config := {decide := true}) only [s45, getNext, getPc, getPS, getPutOther, getPutSame, d44] <;> rfl
      rw [loc,← BitVec.ofNat_add] <;> rfl)
    rfl (QueueExcessActiveBalance.u64At_lt ..) (by unfold Fits;omega)
    (fun _ q => allowData ok (i := 4) (by decide) q)
  have c5 := c4.copy (switchEntry he) ok (by decide) w45
  have p46 : get s46 2 = addr (src a) := by rw [keep45];simp (config := {decide := true}) only [s45, getNext, getPc, getPS, getPutOther, getPutSame, p44] <;> rfl
  have d46 : get s46 5 = addr (dst a) := by rw [keep45];simp (config := {decide := true}) only [s45, getNext, getPc, getPS, getPutOther, getPutSame, d44] <;> rfl
  have e46 : get s46 11 = addr (a.balance-threshold) := by rw [keep45];simp (config := {decide := true}) only [s45, getNext, getPc, getPS, getPutOther, getPutSame, e44] <;> rfl
  obtain ⟨step46,H47⟩ := readStep ha (s := s46) H46 10 2 40 (src a + 8*5)
    (by decide) (by cases (shape a) <;> decide) rfl (by
      have loc : get s46 2 = addr (src a) := by exact p46
      rw [loc,← BitVec.ofNat_add] <;> rfl)
    (fun j hj => by left;unfold Within;rw [← BitVec.ofNat_add,BitVec.toNat_ofNat,Nat.mod_eq_of_lt (by omega)];omega)
  let s47 := (put s46 10 (addr (u64At s46.mem.read8 (src a + 8*5)))).advancePC
  obtain ⟨s48,step47,H48,w47,keep47⟩ := storeNext ha (s := s47) H47 (r 10) 5 40
    (dst a+8*5) (u64At s46.mem.read8 (src a+8*5)) (by cases (shape a) <;> decide) rfl (by
      have loc : get s47 5 = addr (dst a) := by simp (config := {decide := true}) only [s47, getNext, getPc, getPS, getPutOther, getPutSame, d46] <;> rfl
      rw [loc,← BitVec.ofNat_add] <;> rfl)
    rfl (QueueExcessActiveBalance.u64At_lt ..) (by unfold Fits;omega)
    (fun _ q => allowData ok (i := 5) (by decide) q)
  have c6 := c5.copy (switchEntry he) ok (by decide) w47
  have p48 : get s48 2 = addr (src a) := by rw [keep47];simp (config := {decide := true}) only [s47, getNext, getPc, getPS, getPutOther, getPutSame, p46] <;> rfl
  have d48 : get s48 5 = addr (dst a) := by rw [keep47];simp (config := {decide := true}) only [s47, getNext, getPc, getPS, getPutOther, getPutSame, d46] <;> rfl
  have e48 : get s48 11 = addr (a.balance-threshold) := by rw [keep47];simp (config := {decide := true}) only [s47, getNext, getPc, getPS, getPutOther, getPutSame, e46] <;> rfl
  obtain ⟨step48,H49⟩ := readStep ha (s := s48) H48 10 2 48 (src a + 8*6)
    (by decide) (by cases (shape a) <;> decide) rfl (by
      have loc : get s48 2 = addr (src a) := by exact p48
      rw [loc,← BitVec.ofNat_add] <;> rfl)
    (fun j hj => by left;unfold Within;rw [← BitVec.ofNat_add,BitVec.toNat_ofNat,Nat.mod_eq_of_lt (by omega)];omega)
  let s49 := (put s48 10 (addr (u64At s48.mem.read8 (src a + 8*6)))).advancePC
  obtain ⟨s50,step49,H50,w49,keep49⟩ := storeNext ha (s := s49) H49 (r 10) 5 48
    (dst a+8*6) (u64At s48.mem.read8 (src a+8*6)) (by cases (shape a) <;> decide) rfl (by
      have loc : get s49 5 = addr (dst a) := by simp (config := {decide := true}) only [s49, getNext, getPc, getPS, getPutOther, getPutSame, d48] <;> rfl
      rw [loc,← BitVec.ofNat_add] <;> rfl)
    rfl (QueueExcessActiveBalance.u64At_lt ..) (by unfold Fits;omega)
    (fun _ q => allowData ok (i := 6) (by decide) q)
  have c7 := c6.copy (switchEntry he) ok (by decide) w49
  have p50 : get s50 2 = addr (src a) := by rw [keep49];simp (config := {decide := true}) only [s49, getNext, getPc, getPS, getPutOther, getPutSame, p48] <;> rfl
  have d50 : get s50 5 = addr (dst a) := by rw [keep49];simp (config := {decide := true}) only [s49, getNext, getPc, getPS, getPutOther, getPutSame, d48] <;> rfl
  have e50 : get s50 11 = addr (a.balance-threshold) := by rw [keep49];simp (config := {decide := true}) only [s49, getNext, getPc, getPS, getPutOther, getPutSame, e48] <;> rfl
  obtain ⟨step50,H51⟩ := readStep ha (s := s50) H50 10 2 56 (src a + 8*7)
    (by decide) (by cases (shape a) <;> decide) rfl (by
      have loc : get s50 2 = addr (src a) := by exact p50
      rw [loc,← BitVec.ofNat_add] <;> rfl)
    (fun j hj => by left;unfold Within;rw [← BitVec.ofNat_add,BitVec.toNat_ofNat,Nat.mod_eq_of_lt (by omega)];omega)
  let s51 := (put s50 10 (addr (u64At s50.mem.read8 (src a + 8*7)))).advancePC
  obtain ⟨s52,step51,H52,w51,keep51⟩ := storeNext ha (s := s51) H51 (r 10) 5 56
    (dst a+8*7) (u64At s50.mem.read8 (src a+8*7)) (by cases (shape a) <;> decide) rfl (by
      have loc : get s51 5 = addr (dst a) := by simp (config := {decide := true}) only [s51, getNext, getPc, getPS, getPutOther, getPutSame, d50] <;> rfl
      rw [loc,← BitVec.ofNat_add] <;> rfl)
    rfl (QueueExcessActiveBalance.u64At_lt ..) (by unfold Fits;omega)
    (fun _ q => allowData ok (i := 7) (by decide) q)
  have c8 := c7.copy (switchEntry he) ok (by decide) w51
  have p52 : get s52 2 = addr (src a) := by rw [keep51];simp (config := {decide := true}) only [s51, getNext, getPc, getPS, getPutOther, getPutSame, p50] <;> rfl
  have d52 : get s52 5 = addr (dst a) := by rw [keep51];simp (config := {decide := true}) only [s51, getNext, getPc, getPS, getPutOther, getPutSame, d50] <;> rfl
  have e52 : get s52 11 = addr (a.balance-threshold) := by rw [keep51];simp (config := {decide := true}) only [s51, getNext, getPc, getPS, getPutOther, getPutSame, e50] <;> rfl
  obtain ⟨step52,H53⟩ := readStep ha (s := s52) H52 10 2 64 (src a + 8*8)
    (by decide) (by cases (shape a) <;> decide) rfl (by
      have loc : get s52 2 = addr (src a) := by exact p52
      rw [loc,← BitVec.ofNat_add] <;> rfl)
    (fun j hj => by left;unfold Within;rw [← BitVec.ofNat_add,BitVec.toNat_ofNat,Nat.mod_eq_of_lt (by omega)];omega)
  let s53 := (put s52 10 (addr (u64At s52.mem.read8 (src a + 8*8)))).advancePC
  obtain ⟨s54,step53,H54,w53,keep53⟩ := storeNext ha (s := s53) H53 (r 10) 5 64
    (dst a+8*8) (u64At s52.mem.read8 (src a+8*8)) (by cases (shape a) <;> decide) rfl (by
      have loc : get s53 5 = addr (dst a) := by simp (config := {decide := true}) only [s53, getNext, getPc, getPS, getPutOther, getPutSame, d52] <;> rfl
      rw [loc,← BitVec.ofNat_add] <;> rfl)
    rfl (QueueExcessActiveBalance.u64At_lt ..) (by unfold Fits;omega)
    (fun _ q => allowData ok (i := 8) (by decide) q)
  have c9 := c8.copy (switchEntry he) ok (by decide) w53
  have p54 : get s54 2 = addr (src a) := by rw [keep53];simp (config := {decide := true}) only [s53, getNext, getPc, getPS, getPutOther, getPutSame, p52] <;> rfl
  have d54 : get s54 5 = addr (dst a) := by rw [keep53];simp (config := {decide := true}) only [s53, getNext, getPc, getPS, getPutOther, getPutSame, d52] <;> rfl
  have e54 : get s54 11 = addr (a.balance-threshold) := by rw [keep53];simp (config := {decide := true}) only [s53, getNext, getPc, getPS, getPutOther, getPutSame, e52] <;> rfl
  obtain ⟨step54,H55⟩ := readStep ha (s := s54) H54 10 2 72 (src a + 8*9)
    (by decide) (by cases (shape a) <;> decide) rfl (by
      have loc : get s54 2 = addr (src a) := by exact p54
      rw [loc,← BitVec.ofNat_add] <;> rfl)
    (fun j hj => by left;unfold Within;rw [← BitVec.ofNat_add,BitVec.toNat_ofNat,Nat.mod_eq_of_lt (by omega)];omega)
  let s55 := (put s54 10 (addr (u64At s54.mem.read8 (src a + 8*9)))).advancePC
  obtain ⟨s56,step55,H56,w55,keep55⟩ := storeNext ha (s := s55) H55 (r 10) 5 72
    (dst a+8*9) (u64At s54.mem.read8 (src a+8*9)) (by cases (shape a) <;> decide) rfl (by
      have loc : get s55 5 = addr (dst a) := by simp (config := {decide := true}) only [s55, getNext, getPc, getPS, getPutOther, getPutSame, d54] <;> rfl
      rw [loc,← BitVec.ofNat_add] <;> rfl)
    rfl (QueueExcessActiveBalance.u64At_lt ..) (by unfold Fits;omega)
    (fun _ q => allowData ok (i := 9) (by decide) q)
  have c10 := c9.copy (switchEntry he) ok (by decide) w55
  have d56 : get s56 5 = addr (dst a) := by rw [keep55];simp (config := {decide := true}) only [s55, getNext, getPc, getPS, getPutOther, getPutSame, d54] <;> rfl
  have e56 : get s56 11 = addr (a.balance-threshold) := by rw [keep55];simp (config := {decide := true}) only [s55, getNext, getPc, getPS, getPutOther, getPutSame, e54] <;> rfl
  have rest := pad he ha _ H56 d56 e56 ok c10
  obtain ⟨f,walk,post⟩ := rest
  exact ⟨f,step36 _ _ (step37 _ _ (step38 _ _ (step39 _ _ (step40 _ _ (step41 _ _ (step42 _ _ (step43 _ _ (step44 _ _ (step45 _ _ (step46 _ _ (step47 _ _ (step48 _ _ (step49 _ _ (step50 _ _ (step51 _ _ (step52 _ _ (step53 _ _ (step54 _ _ (step55 _ _ (walk)))))))))))))))))))),post⟩

private theorem commit {e : Env} {a : Args} {m : Lantern.Reference.Memory}
    (he : Entry m a) (ha : admitted e m a) (s31 : State) (H31 : Ready e a 31 s31)
    (x0 : get s31 0 = addr (a.state))
    (x8 : get s31 8 = addr (cell a))
    (x11 : get s31 11 = addr (a.balance))
    (x12 : get s31 12 = addr (threshold))
    (x14 : get s31 14 = addr (a.state+head (shape a)/4096*4096))
    (x9 : get s31 9 = addr (a.count))
    (x5 : get s31 5 = addr (offset a))
    (x2 : get s31 2 = addr (src a))
    (mem : s31.mem.read8 = switched m a) (ok : Good a) :
    Runs e m a s31 (commitLog e a) := by
  have hb := he.bounds
  let s32 := (put s31 9 (addr (a.count+1))).advancePC
  obtain ⟨step31,H32⟩ := logicalStep ha (s := s31) H31 9 (addr (a.count+1))
    (by decide) (by cases (shape a) <;> decide) (immOp .ADD 9 9 1) rfl (by
      change (put s31 9 (AddWithCarry64 (get s31 9) 1 false).1).advancePC = _
      rw [addWithCarry64_false_res,x9];simp only [addr,BitVec.ofNat_add];rfl)
    (Event.mk.injEq .. |>.mpr ⟨H31.pc,H31.sp,rfl,rfl⟩) rfl rfl
  obtain ⟨s33,step32,H33,w32,keep32⟩ := storeNext ha (s := s32) H32 (r 9) 14
    (head (shape a)%4096+8) (base a+8) (a.count+1) (by cases (shape a) <;> decide) rfl (by
      have high : get s32 14 = addr (a.state+head (shape a)/4096*4096) := by simp (config := {decide := true}) only [s32, getNext, getPc, getPS, getPutOther, getPutSame, x14] <;> rfl
      rw [high,← BitVec.ofNat_add];unfold base;congr 1;omega)
    rfl (by omega) (by unfold Fits;omega) (fun _ h => allowCount ok h)
  obtain ⟨s34,step33,H34,w33,keep33⟩ := storeNext ha (s := s33) H33 (r 12) 8 0 (cell a) threshold
    (by cases (shape a) <;> decide) rfl (by
      rw [keep32,show get s32 8 = get s31 8 from rfl,x8,← BitVec.ofNat_add];rfl)
    (by change get s33 12 = _;rw [keep32,show get s32 12 = get s31 12 from rfl,x12])
    (by decide) (by unfold Fits;omega) (fun _ h => allowBalance ok h)
  have mem32 : s32.mem.read8 = switched m a := mem
  rw [mem32] at w32
  have pref := start he ok w32 w33
  let s35 := (put s34 11 (addr (a.balance-threshold))).advancePC
  obtain ⟨step34,H35⟩ := logicalStep ha (s := s34) H34 11 (addr (a.balance-threshold))
    (by decide) (by cases (shape a) <;> decide) (regOp .SUB (r 11) (r 11) (r 12)) rfl (by
      have lhs : get s34 11 = addr a.balance := by simp (config := {decide := true}) only [getNext, getPc, getPS, getPutOther, getPutSame, keep33, keep32, s32, x11] <;> rfl
      have rhs : get s34 12 = addr threshold := by simp (config := {decide := true}) only [getNext, getPc, getPS, getPutOther, getPutSame, keep33, keep32, s32, x12] <;> rfl
      have hz := Nat.sub_add_cancel (Nat.le_of_lt ok.excess)
      rw [subRegStep,lhs,rhs,← hz];unfold addr;rw [BitVec.ofNat_add,BitVec.add_sub_cancel,Nat.add_sub_cancel])
    (Event.mk.injEq .. |>.mpr ⟨H34.pc,H34.sp,rfl,rfl⟩) rfl rfl
  let s36 := (put s35 5 (addr (dst a))).advancePC
  obtain ⟨step35,H36⟩ := logicalStep ha (s := s35) H35 5 (addr (dst a))
    (by decide) (by cases (shape a) <;> decide) (regOp .ADD (r 5) (r 0) (r 5)) rfl (by
      have st : get s35 0 = addr a.state := by simp (config := {decide := true}) only [s35, getNext, getPc, getPS, getPutOther, getPutSame, keep33, keep32, s32, x0] <;> rfl
      have off : get s35 5 = addr (offset a) := by simp (config := {decide := true}) only [s35, getNext, getPc, getPS, getPutOther, getPutSame, keep33, keep32, s32, x5] <;> rfl
      rw [addRegStep,st,off,← BitVec.ofNat_add];rfl)
    (Event.mk.injEq .. |>.mpr ⟨H35.pc,H35.sp,rfl,rfl⟩) rfl rfl
  have rest := copy he ha _ H36 rfl (by simp (config := {decide := true}) only [s36, s35, getNext, getPc, getPS, getPutOther, getPutSame, keep33, keep32, s32, x2] <;> rfl) (by simp (config := {decide := true}) only [s36, s35, getNext, getPc, getPS, getPutOther, getPutSame, keep33, keep32, s32, x11] <;> rfl) ok pref
  obtain ⟨f,walk,post⟩ := rest
  exact ⟨f,step31 _ _ (step32 _ _ (step33 _ _ (step34 _ _ (step35 _ _ (walk))))),post⟩
private theorem condHI (x y : BitVec 64) :
    ConditionHolds .HI (AddWithCarry64 x (~~~y) true).2 = decide (y.toNat < x.toNat) := by
  simp only [ConditionHolds,subC,subZ]
  apply Bool.eq_iff_iff.mpr
  simp only [Bool.and_eq_true,Bool.not_eq_true',decide_eq_false_iff_not,decide_eq_true_eq,beq_iff_eq]
  simp only [Bool.not_eq_false',Bool.or_eq_false_iff,Bool.and_eq_false_iff,decide_eq_true_eq,decide_eq_false_iff_not,beq_eq_false_iff_ne] <;> bv_omega
private theorem getStore (s : State) (m : Arm64.Memory) (i : Nat) : get (s.setMem m) i = get s i := by rfl

private theorem storePrefix {e : Env} {a : Args} {m : Lantern.Reference.Memory}
    (he : Entry m a) (ha : admitted e m a) (s26 : State) (H26 : Ready e a 26 s26)
    (mem : s26.mem.read8 = m) (hs : space a)
    (loc : get s26 2 + 48 = addr (credential a)) (val : get s26 10 = 2) :
    let s27 := (s26.setMem (s26.mem.write8 (addr (credential a)) 2)).advancePC
    Fragment e s26 s27 (octetLog e 26 true (credential a)) ∧ Ready e a 27 s27 ∧
    s27.mem.read8 = switched m a := by
  have hb := he.bounds
  have df : Fits (credential a) 1 := by unfold Fits credential;omega
  have wr : s26.mem.canWrite (get s26 2 + 48) 1 = true := by
    rw [loc]
    simpa [Arm64.Memory.canWrite,Arm64.Memory.allPerm,H26.mem.perm] using
      (ha.2.writePerm _ (allowPrefix hs (addrIn (i:=0) df (by decide)))).2
  let s27 := (s26.setMem (s26.mem.write8 (addr (credential a)) 2)).advancePC
  have step26 : Fragment e s26 s27 (octetLog e 26 true (credential a)) := by
    apply single ha.1 H26.mem.loaded H26.running H26.pc (by cases shape a <;> decide)
      (.str .B8 (r 10) (.Offset (r 2) 48)) rfl rfl rfl
    · rw [writeOctet _ _ wr,loc,val];rfl
    · exact Event.mk.injEq .. |>.mpr ⟨H26.pc,H26.sp,
        congrArg (fun p => [DataAccess.mk true p 1]) loc,rfl⟩
  have H27 : Ready e a 27 s27 := by
    refine ⟨advancePcAt (s := s26.setMem _) H26.pc,H26.running,
      ⟨codeAfterByte ha.1 df 2 (fun q hq => ha.2.dataApart q (allowPrefix hs hq)) H26.mem.loaded,?_,?_⟩,
      H26.sp,H26.fp,H26.saved⟩
    · intro q; exact (perm_write8 _ _ _ _).trans (H26.mem.perm q)
    · intro q hq;exact isLazyFree_write8_false _ _ _ _ (H26.mem.lazyOk q hq)
  have after : s27.mem.read8 = switched m a := by
    funext q
    unfold switched
    change (s26.mem.write8 (addr (credential a)) 2).read8 _ = _
    split
    · next eq => subst q;exact read8_write8_eq _ _ _
    · next ne => rw [read8_write8_ne _ _ ne,mem]
  exact ⟨step26,H27,after⟩

private theorem setCredential {e : Env} {a : Args} {m : Lantern.Reference.Memory}
    (he : Entry m a) (ha : admitted e m a) (s22 : State) (H22 : Ready e a 22 s22)
    (x0 : get s22 0 = addr (a.state))
    (x1 : get s22 1 = addr (a.pos))
    (x8 : get s22 8 = addr (cell a))
    (x11 : get s22 11 = addr (a.balance))
    (x12 : get s22 12 = addr (threshold))
    (x13 : get s22 13 = addr (a.state+balRef (shape a)/4096*4096))
    (x14 : get s22 14 = addr (a.state+head (shape a)/4096*4096))
    (x9 : get s22 9 = addr (a.count))
    (x5 : get s22 5 = addr (offset a))
    (mem : s22.mem.read8 = m) (hs : space a) :
    Runs e m a s22 (prefixLog e a) := by
  have hb := he.bounds
  obtain ⟨step22,H23⟩ := readStep ha (s := s22) H22 2 13 (balRef (shape a)%4096-16) (valRef a)
    (by decide) (by cases (shape a) <;> decide) rfl (by
      have high : get s22 13 = addr (a.state+balRef (shape a)/4096*4096) := by exact x13
      rw [high,← BitVec.ofNat_add]
      unfold valRef
      cases shape a <;> rw [Nat.add_assoc] <;> rfl)
    (fun j hj => by left;unfold Within;rw [← BitVec.ofNat_add,BitVec.toNat_ofNat,Nat.mod_eq_of_lt (by omega)];omega)
  have val22 : u64At s22.mem.read8 (valRef a) = a.vals := by
    rw [mem]
    exact he.valsEq
  rw [val22] at step22 H23
  let s23 := (put s22 2 (addr (a.vals))).advancePC
  let s24 := (put s23 2 (addr (a.state+a.vals))).advancePC
  obtain ⟨step23,H24⟩ := logicalStep ha (s := s23) H23 2 (addr (a.state+a.vals))
    (by decide) (by cases (shape a) <;> decide) (regOp .ADD (r 2) (r 0) (r 2)) rfl (by
      have st : get s23 0 = addr a.state := by simp (config := {decide := true}) only [s23, getNext, getPc, getPS, getPutOther, getPutSame, x0] <;> rfl
      rw [addRegStep,st,show get s23 2 = addr a.vals from rfl,← BitVec.ofNat_add])
    (Event.mk.injEq .. |>.mpr ⟨H23.pc,H23.sp,rfl,rfl⟩) rfl rfl
  let s25 := (put s24 2 (addr (src a))).advancePC
  obtain ⟨step24,H25⟩ := logicalStep ha (s := s24) H24 2 (addr (src a))
    (by decide) (by cases (shape a) <;> decide) (.addSubShift .W64 .ADD (r 2) (r 2) (r 1) .LSL 7) rfl (by
      have effect : e.prog.evalInst (.addSubShift .W64 .ADD (r 2) (r 2) (r 1) .LSL 7) s24 =
          (put s24 2 (get s24 2 + (get s24 1 <<< 7))).advancePC := by
        simp [Program.evalInst,execInstWithSvc,evalAddSub,State.writeReg,State.readReg,addWithCarry64_false_res] <;> rfl
      have pos : get s24 1 = addr a.pos := by simp (config := {decide := true}) only [s24, s23, getNext, getPc, getPS, getPutOther, getPutSame, x1] <;> rfl
      have shifted : addr a.pos <<< 7 = addr (a.pos*128) := by
        apply BitVec.eq_of_toNat_eq
        rw [BitVec.toNat_shiftLeft,BitVec.toNat_ofNat,Nat.mod_eq_of_lt he.bounds.2.1,Nat.shiftLeft_eq];rfl
      rw [effect,pos,shifted,show get s24 2 = addr (a.state+a.vals) from rfl,← BitVec.ofNat_add];rfl)
    (Event.mk.injEq .. |>.mpr ⟨H24.pc,H24.sp,rfl,rfl⟩) rfl rfl
  let s26 := (put s25 10 (addr (2))).advancePC
  obtain ⟨step25,H26⟩ := logicalStep ha (s := s25) H25 10 (addr (2))
    (by decide) (by cases (shape a) <;> decide) (movZ 10 2) rfl (by rw [movZStep];rfl)
    (Event.mk.injEq .. |>.mpr ⟨H25.pc,H25.sp,rfl,rfl⟩) rfl rfl
  have loc : get s26 2 + 48 = addr (credential a) := by
    change addr (src a) + addr 48 = _
    rw [← BitVec.ofNat_add];rfl
  let s27 := (s26.setMem (s26.mem.write8 (addr (credential a)) 2)).advancePC
  obtain ⟨step26,H27,after⟩ := storePrefix he ha _ H26 mem hs loc rfl
  change Ready e a 27 s27 at H27
  change s27.mem.read8 = switched m a at after
  let s28 := (s27.setPState (AddWithCarry64 (addr (a.balance)) (~~~(addr (threshold))) true).2).advancePC
  have step27 : Fragment e s27 s28 (quiet e 27) :=
    single ha.1 H27.mem.loaded H27.running H27.pc (by cases (shape a) <;> decide)
      (regOp .SUBS .xzr (r 11) (r 12)) rfl rfl rfl (by
        have left : get s27 11 = addr a.balance := by simp (config := {decide := true}) only [s27, s26, s25, s24, s23, getNext, getPc, getPS, getPutOther, getPutSame, getStore, x11] <;> rfl
        have right : get s27 12 = addr threshold := by simp (config := {decide := true}) only [s27, s26, s25, s24, s23, getNext, getPc, getPS, getPutOther, getPutSame, getStore, x12] <;> rfl
        rw [cmpStep,left,right]) (Event.mk.injEq .. |>.mpr ⟨H27.pc,H27.sp,rfl,rfl⟩)
  have H28 : Ready e a 28 s28 := H27.flags _
  have step28 : Fragment e s28 (if threshold < a.balance then s28.setPC (s28.pc+12) else s28.advancePC) (quiet e 28) :=
    single ha.1 H28.mem.loaded H28.running H28.pc (by cases (shape a) <;> decide)
      (.bCond .HI 12) rfl rfl rfl (by
        change (if ConditionHolds .HI (AddWithCarry64 (addr (a.balance)) (~~~(addr (threshold))) true).2 then
          s28.setPC (s28.pc+12) else s28.advancePC) = _
        simp only [condHI,decide_eq_true_eq,BitVec.toNat_ofNat,Nat.mod_eq_of_lt hb.2.2.1,Nat.mod_eq_of_lt (by decide : threshold < 2^64)])
      (Event.mk.injEq .. |>.mpr ⟨H28.pc,H28.sp,rfl,rfl⟩)
  have rest : Runs e m a (if threshold < a.balance then s28.setPC (s28.pc+12) else s28.advancePC)
      (if threshold < a.balance then commitLog e a else [quiet e 29,quiet e 30]) := by
    by_cases nz : threshold < a.balance
    · rw [ite_eq_left nz,ite_eq_left nz]
      apply commit he ha _ (H28.jump 12 (by decide))
      · simp (config := {decide := true}) only [s28, s27, s26, s25, s24, s23, getNext, getPc, getPS, getPutOther, getPutSame, getStore, x0] <;> rfl
      · simp (config := {decide := true}) only [s28, s27, s26, s25, s24, s23, getNext, getPc, getPS, getPutOther, getPutSame, getStore, x8] <;> rfl
      · simp (config := {decide := true}) only [s28, s27, s26, s25, s24, s23, getNext, getPc, getPS, getPutOther, getPutSame, getStore, x11] <;> rfl
      · simp (config := {decide := true}) only [s28, s27, s26, s25, s24, s23, getNext, getPc, getPS, getPutOther, getPutSame, getStore, x12] <;> rfl
      · simp (config := {decide := true}) only [s28, s27, s26, s25, s24, s23, getNext, getPc, getPS, getPutOther, getPutSame, getStore, x14] <;> rfl
      · simp (config := {decide := true}) only [s28, s27, s26, s25, s24, s23, getNext, getPc, getPS, getPutOther, getPutSame, getStore, x9] <;> rfl
      · simp (config := {decide := true}) only [s28, s27, s26, s25, s24, s23, getNext, getPc, getPS, getPutOther, getPutSame, getStore, x5] <;> rfl
      · simp (config := {decide := true}) only [s28, s27, s26, s25, s24, s23, getNext, getPc, getPS, getPutOther, getPutSame, getStore] <;> rfl
      · exact after
      · exact ⟨nz,hs⟩
    · rw [ite_eq_right nz,ite_eq_right nz]
      apply finish29 ha _ H28.follow
      change Post m a 0 s27.mem.read8
      rw [after];exact noExcess he hs nz
  obtain ⟨f,walk,post⟩ := rest
  exact ⟨f,step22 _ _ (step23 _ _ (step24 _ _ (step25 _ _ (step26 _ _ (step27 _ _ (step28 _ _ (walk))))))),post⟩

private theorem checkRoom {e : Env} {a : Args} {m : Lantern.Reference.Memory}
    (he : Entry m a) (ha : admitted e m a) (s15 : State) (H15 : Ready e a 15 s15)
    (x0 : get s15 0 = addr (a.state))
    (x1 : get s15 1 = addr (a.pos))
    (x8 : get s15 8 = addr (cell a))
    (x11 : get s15 11 = addr (a.balance))
    (x12 : get s15 12 = addr (threshold))
    (x13 : get s15 13 = addr (a.state+balRef (shape a)/4096*4096))
    (x14 : get s15 14 = addr (a.state+head (shape a)/4096*4096))
    (x9 : get s15 9 = addr (a.count))
    (x5 : get s15 5 = addr (a.start))
    (x6 : get s15 6 = addr (a.next))
    (mem : s15.mem.read8 = m) (cap : a.count >>> (shape a).bits = 0) :
    Runs e m a s15 (roomLog e a) := by
  have hb := he.bounds
  let s16 := (put s15 7 (addr (192))).advancePC
  obtain ⟨step15,H16⟩ := logicalStep ha (s := s15) H15 7 (addr (192))
    (by decide) (by cases (shape a) <;> decide) (movZ 7 192) rfl (by rw [movZStep];rfl)
    (Event.mk.injEq .. |>.mpr ⟨H15.pc,H15.sp,rfl,rfl⟩) rfl rfl
  let s17 := (put s16 5 (addr (offset a))).advancePC
  obtain ⟨step16,H17⟩ := logicalStep ha (s := s16) H16 5 (addr (offset a))
    (by decide) (by cases (shape a) <;> decide) (.dataProc3 .W64 .MADD (r 5) (r 9) (r 7) (r 5)) rfl (by
      change (put s16 5 (get s16 5 + get s16 9 * get s16 7)).advancePC = _
      simp (config := {decide := true}) only [s16,getNext,getPutSame,getPutOther,x5,x9,offset,addr,BitVec.ofNat_mul,BitVec.ofNat_add] <;> rfl)
    (Event.mk.injEq .. |>.mpr ⟨H16.pc,H16.sp,rfl,rfl⟩) rfl rfl
  let s18 := (put s17 6 (addr (room a))).advancePC
  obtain ⟨step17,H18⟩ := logicalStep ha (s := s17) H17 6 (addr (room a))
    (by decide) (by cases (shape a) <;> decide) (regOp .SUB (r 6) (r 6) (r 5)) rfl (by
      have left : get s17 6 = addr a.next := by simp (config := {decide := true}) only [s17, s16, getNext, getPc, getPS, getPutOther, getPutSame, x6] <;> rfl
      rw [subRegStep,left,show get s17 5 = addr (offset a) from rfl,he.roomEq])
    (Event.mk.injEq .. |>.mpr ⟨H17.pc,H17.sp,rfl,rfl⟩) rfl rfl
  let s19 := (s18.setPState (AddWithCarry64 (addr (room a)) (~~~(addr (192))) true).2).advancePC
  have step18 : Fragment e s18 s19 (quiet e 18) :=
    single ha.1 H18.mem.loaded H18.running H18.pc (by cases (shape a) <;> decide)
      (regOp .SUBS .xzr (r 6) (r 7)) rfl rfl rfl (by
        rw [cmpStep];rfl) (Event.mk.injEq .. |>.mpr ⟨H18.pc,H18.sp,rfl,rfl⟩)
  have H19 : Ready e a 19 s19 := H18.flags _
  have rm : room a < 2^64 := by unfold room;omega
  have step19 : Fragment e s19 (if 192 ≤ room a then s19.setPC (s19.pc+12) else s19.advancePC) (quiet e 19) :=
    single ha.1 H19.mem.loaded H19.running H19.pc (by cases (shape a) <;> decide)
      (.bCond .CS 12) rfl rfl rfl (by
        change (if ConditionHolds .CS (AddWithCarry64 (addr (room a)) (~~~(addr (192))) true).2 then
          s19.setPC (s19.pc+12) else s19.advancePC) = _
        simp only [ConditionHolds,subC,decide_eq_true_eq,BitVec.toNat_ofNat,Nat.mod_eq_of_lt rm,Nat.mod_eq_of_lt (by decide : 192 < 2^64)])
      (Event.mk.injEq .. |>.mpr ⟨H19.pc,H19.sp,rfl,rfl⟩)
  have rest : Runs e m a (if 192 ≤ room a then s19.setPC (s19.pc+12) else s19.advancePC)
      (if 192 ≤ room a then prefixLog e a else [quiet e 20,quiet e 21]) := by
    by_cases fit : 192 ≤ room a
    · rw [ite_eq_left fit,ite_eq_left fit]
      apply setCredential he ha _ (H19.jump 12 (by decide))
      · simp (config := {decide := true}) only [s19, s18, s17, s16, getNext, getPc, getPS, getPutOther, getPutSame, x0] <;> rfl
      · simp (config := {decide := true}) only [s19, s18, s17, s16, getNext, getPc, getPS, getPutOther, getPutSame, x1] <;> rfl
      · simp (config := {decide := true}) only [s19, s18, s17, s16, getNext, getPc, getPS, getPutOther, getPutSame, x8] <;> rfl
      · simp (config := {decide := true}) only [s19, s18, s17, s16, getNext, getPc, getPS, getPutOther, getPutSame, x11] <;> rfl
      · simp (config := {decide := true}) only [s19, s18, s17, s16, getNext, getPc, getPS, getPutOther, getPutSame, x12] <;> rfl
      · simp (config := {decide := true}) only [s19, s18, s17, s16, getNext, getPc, getPS, getPutOther, getPutSame, x13] <;> rfl
      · simp (config := {decide := true}) only [s19, s18, s17, s16, getNext, getPc, getPS, getPutOther, getPutSame, x14] <;> rfl
      · simp (config := {decide := true}) only [s19, s18, s17, s16, getNext, getPc, getPS, getPutOther, getPutSame, x9] <;> rfl
      · simp (config := {decide := true}) only [s19, s18, s17, s16, getNext, getPc, getPS, getPutOther, getPutSame, x5] <;> rfl
      · exact mem
      · exact (enough he).mpr ⟨cap,fit⟩
    · rw [ite_eq_right fit,ite_eq_right fit]
      apply finish20 ha _ H19.follow
      change Post m a 1 s15.mem.read8
      rw [mem];exact postError (fun h => fit h.2)
  obtain ⟨f,walk,post⟩ := rest
  exact ⟨f,step15 _ _ (step16 _ _ (step17 _ _ (step18 _ _ (step19 _ _ (walk))))),post⟩

private theorem checkCap {e : Env} {a : Args} {m : Lantern.Reference.Memory}
    (he : Entry m a) (ha : admitted e m a) (s9 : State) (H9 : Ready e a 9 s9)
    (x0 : get s9 0 = addr (a.state))
    (x1 : get s9 1 = addr (a.pos))
    (x8 : get s9 8 = addr (cell a))
    (x11 : get s9 11 = addr (a.balance))
    (x12 : get s9 12 = addr (threshold))
    (x13 : get s9 13 = addr (a.state+balRef (shape a)/4096*4096))
    (mem : s9.mem.read8 = m)  :
    Runs e m a s9 (capLog e a) := by
  have hb := he.bounds
  let s10 := (put s9 14 (addr (a.state+head (shape a)/4096*4096))).advancePC
  obtain ⟨step9,H10⟩ := logicalStep ha (s := s9) H9 14 (addr (a.state+head (shape a)/4096*4096))
    (by decide) (by cases (shape a) <;> decide) (high 14 (head (shape a))) rfl (by
      have eq : ∀ p, e.prog.evalInst (high 14 (head p)) s9 =
          (put s9 14 (get s9 0 + addr (head p/4096*4096))).advancePC := by
        intro p; cases p <;> simp [Program.evalInst,execInstWithSvc,evalAddSub,State.writeReg,
          State.readReg,addWithCarry64_false_res] <;> rfl
      have state : get s9 0 = addr a.state := by exact x0
      rw [eq,state,← BitVec.ofNat_add])
    (Event.mk.injEq .. |>.mpr ⟨H9.pc,H9.sp,rfl,rfl⟩) rfl rfl
  obtain ⟨step10,H11⟩ := readStep ha (s := s10) H10 5 14 (head (shape a)%4096) (base a)
    (by decide) (by cases (shape a) <;> decide) rfl (by
      have high : get s10 14 = addr (a.state+head (shape a)/4096*4096) := by simp (config := {decide := true}) only [s10, getNext, getPc, getPS, getPutOther, getPutSame] <;> rfl
      rw [high,← BitVec.ofNat_add]
      unfold base
      cases shape a <;> rw [Nat.add_assoc] <;> rfl)
    (fun j hj => by left;unfold Within;rw [← BitVec.ofNat_add,BitVec.toNat_ofNat,Nat.mod_eq_of_lt (by omega)];omega)
  have val10 : u64At s10.mem.read8 (base a) = a.start := by
    change u64At s9.mem.read8 _ = _;rw [mem]
    exact he.startEq
  rw [val10] at step10 H11
  let s11 := (put s10 5 (addr (a.start))).advancePC
  obtain ⟨step11,H12⟩ := readStep ha (s := s11) H11 9 14 (head (shape a)%4096+8) (base a+8)
    (by decide) (by cases (shape a) <;> decide) rfl (by
      have high : get s11 14 = addr (a.state+head (shape a)/4096*4096) := by simp (config := {decide := true}) only [s11, s10, getNext, getPc, getPS, getPutOther, getPutSame] <;> rfl
      rw [high,← BitVec.ofNat_add]
      unfold base
      cases shape a <;> rw [Nat.add_assoc] <;> rfl)
    (fun j hj => by left;unfold Within;rw [← BitVec.ofNat_add,BitVec.toNat_ofNat,Nat.mod_eq_of_lt (by omega)];omega)
  have val11 : u64At s11.mem.read8 (base a+8) = a.count := by
    change u64At s9.mem.read8 _ = _;rw [mem]
    exact he.countEq
  rw [val11] at step11 H12
  let s12 := (put s11 9 (addr (a.count))).advancePC
  obtain ⟨step12,H13⟩ := readStep ha (s := s12) H12 6 14 (head (shape a)%4096+16) (base a+16)
    (by decide) (by cases (shape a) <;> decide) rfl (by
      have high : get s12 14 = addr (a.state+head (shape a)/4096*4096) := by simp (config := {decide := true}) only [s12, s11, s10, getNext, getPc, getPS, getPutOther, getPutSame] <;> rfl
      rw [high,← BitVec.ofNat_add]
      unfold base
      cases shape a <;> rw [Nat.add_assoc] <;> rfl)
    (fun j hj => by left;unfold Within;rw [← BitVec.ofNat_add,BitVec.toNat_ofNat,Nat.mod_eq_of_lt (by omega)];omega)
  have val12 : u64At s12.mem.read8 (base a+16) = a.next := by
    change u64At s9.mem.read8 _ = _;rw [mem]
    exact he.nextEq
  rw [val12] at step12 H13
  let s13 := (put s12 6 (addr (a.next))).advancePC
  let s14 := (put s13 7 (addr (a.count >>> (shape a).bits))).advancePC
  obtain ⟨step13,H14⟩ := logicalStep ha (s := s13) H13 7 (addr (a.count >>> (shape a).bits))
    (by decide) (by cases shape a <;> decide) (.bitfield .W64 .UBFM (r 7) (r 9) (shape a).bits 63) rfl (by
      have sh : ∀ p : Shape, e.prog.evalInst
          (.bitfield .W64 .UBFM (r 7) (r 9) p.bits 63) s13 =
          (put s13 7 (get s13 9 >>> p.bits)).advancePC := by
        intro p; cases p <;> rfl
      rw [sh,show get s13 9 = addr a.count from rfl,shiftNat he])
    (Event.mk.injEq .. |>.mpr ⟨H13.pc,H13.sp,rfl,rfl⟩) rfl rfl
  have step14 : Fragment e s14 (if a.count >>> (shape a).bits = 0 then s14.advancePC else
        s14.setPC (s14.pc+24)) (quiet e 14) :=
    single ha.1 H14.mem.loaded H14.running H14.pc (by cases shape a <;> decide)
      (.cbz .W64 true (r 7) 24) rfl rfl rfl (by
        change (if !(addr (a.count >>> (shape a).bits) == 0) then s14.setPC (s14.pc+24)
          else s14.advancePC) = _
        simp only [Bool.not_eq_true',beq_eq_false_iff_ne,ne_eq,shifted he,ite_not])
      (Event.mk.injEq .. |>.mpr ⟨H14.pc,H14.sp,rfl,rfl⟩)
  have rest : Runs e m a (if a.count >>> (shape a).bits = 0 then s14.advancePC else s14.setPC (s14.pc+24))
      (if a.count >>> (shape a).bits = 0 then roomLog e a else [quiet e 20,quiet e 21]) := by
    by_cases good : a.count >>> (shape a).bits = 0
    · rw [ite_eq_left good,ite_eq_left good]
      apply checkRoom he ha _ H14.follow
      · simp (config := {decide := true}) only [s14, s13, s12, s11, s10, getNext, getPc, getPS, getPutOther, getPutSame, x0] <;> rfl
      · simp (config := {decide := true}) only [s14, s13, s12, s11, s10, getNext, getPc, getPS, getPutOther, getPutSame, x1] <;> rfl
      · simp (config := {decide := true}) only [s14, s13, s12, s11, s10, getNext, getPc, getPS, getPutOther, getPutSame, x8] <;> rfl
      · simp (config := {decide := true}) only [s14, s13, s12, s11, s10, getNext, getPc, getPS, getPutOther, getPutSame, x11] <;> rfl
      · simp (config := {decide := true}) only [s14, s13, s12, s11, s10, getNext, getPc, getPS, getPutOther, getPutSame, x12] <;> rfl
      · simp (config := {decide := true}) only [s14, s13, s12, s11, s10, getNext, getPc, getPS, getPutOther, getPutSame, x13] <;> rfl
      · simp (config := {decide := true}) only [s14, s13, s12, s11, s10, getNext, getPc, getPS, getPutOther, getPutSame] <;> rfl
      · simp (config := {decide := true}) only [s14, s13, s12, s11, s10, getNext, getPc, getPS, getPutOther, getPutSame] <;> rfl
      · simp (config := {decide := true}) only [s14, s13, s12, s11, s10, getNext, getPc, getPS, getPutOther, getPutSame] <;> rfl
      · simp (config := {decide := true}) only [s14, s13, s12, s11, s10, getNext, getPc, getPS, getPutOther, getPutSame] <;> rfl
      · exact mem
      · exact good
    · rw [ite_eq_right good,ite_eq_right good]
      apply finish20 ha _ (H14.jump 24 (by decide))
      change Post m a 1 s9.mem.read8
      rw [mem];exact postError (fun h => good ((enough he).mp h).1)
  obtain ⟨f,walk,post⟩ := rest
  exact ⟨f,step9 _ _ (step10 _ _ (step11 _ _ (step12 _ _ (step13 _ _ (step14 _ _ (walk)))))),post⟩
theorem execution (e : Env) (m : Lantern.Reference.Memory) (a : Args)
    (he : Entry m a) (ha : admitted e m a) :
    Runs e m a e.state (footprint e m a) := by
  let s0 := e.state
  have H0 : Ready e a 0 s0 :=
    ⟨by simpa [s0,pcAt,ha.1.offset] using ha.2.pc,ha.2.running,
      ⟨ha.2.loaded,fun _ => rfl,fun _ h => h⟩,rfl,rfl,fun _ _ _ => rfl⟩
  have mem : s0.mem.read8 = m := funext ha.2.memory
  have x0 : get s0 0 = addr a.state := ha.2.argRegs 0 (by simp [argsList])
  have x1 : get s0 1 = addr a.index := ha.2.argRegs 1 (by simp [argsList])
  have hb := he.bounds
  obtain ⟨step0,H1⟩ := readStep ha (s := s0) H0 1 1 0 (a.index)
    (by decide) (by cases (shape a) <;> decide) rfl (by
      have loc : get s0 1 = addr (a.index) := by exact x1
      rw [loc,← BitVec.ofNat_add] <;> rfl)
    (fun j hj => by rw [← BitVec.ofNat_add];exact .inr (addrIn he.indexFit hj))
  have val0 : u64At s0.mem.read8 (a.index) = a.pos := by
    change u64At s0.mem.read8 _ = _
    rw [mem];exact he.indexEq
  rw [val0] at step0 H1
  let s1 := (put s0 1 (addr (a.pos))).advancePC
  let s2 := (put s1 13 (addr (a.state+balRef (shape a)/4096*4096))).advancePC
  obtain ⟨step1,H2⟩ := logicalStep ha (s := s1) H1 13 (addr (a.state+balRef (shape a)/4096*4096))
    (by decide) (by cases (shape a) <;> decide) (high 13 (balRef (shape a))) rfl (by
      have eq : ∀ p, e.prog.evalInst (high 13 (balRef p)) s1 =
          (put s1 13 (get s1 0 + addr (balRef p/4096*4096))).advancePC := by
        intro p; cases p <;> simp [Program.evalInst,execInstWithSvc,evalAddSub,State.writeReg,
          State.readReg,addWithCarry64_false_res] <;> rfl
      have state : get s1 0 = addr a.state := by simp (config := {decide := true}) only [s1, getNext, getPc, getPS, getPutOther, getPutSame, x0] <;> rfl
      rw [eq,state,← BitVec.ofNat_add])
    (Event.mk.injEq .. |>.mpr ⟨H1.pc,H1.sp,rfl,rfl⟩) rfl rfl
  obtain ⟨step2,H3⟩ := readStep ha (s := s2) H2 8 13 (balRef (shape a)%4096) (header a)
    (by decide) (by cases (shape a) <;> decide) rfl (by
      have high : get s2 13 = addr (a.state+balRef (shape a)/4096*4096) := by rfl
      rw [high,← BitVec.ofNat_add]
      unfold header
      cases shape a <;> rw [Nat.add_assoc] <;> rfl)
    (fun j hj => by left;unfold Within;rw [← BitVec.ofNat_add,BitVec.toNat_ofNat,Nat.mod_eq_of_lt (by omega)];omega)
  have val2 : u64At s2.mem.read8 (header a) = a.bals := by
    change u64At s0.mem.read8 _ = _;rw [mem]
    exact he.balsEq
  rw [val2] at step2 H3
  let s3 := (put s2 8 (addr (a.bals))).advancePC
  let s4 := (put s3 8 (addr (a.state+a.bals))).advancePC
  obtain ⟨step3,H4⟩ := logicalStep ha (s := s3) H3 8 (addr (a.state+a.bals))
    (by decide) (by cases (shape a) <;> decide) (regOp .ADD (r 8) (r 0) (r 8)) rfl (by
      have st : get s3 0 = addr a.state := by simp (config := {decide := true}) only [s3, s2, s1, getNext, getPc, getPS, getPutOther, getPutSame, x0] <;> rfl
      rw [addRegStep,st,show get s3 8 = addr a.bals from rfl,← BitVec.ofNat_add])
    (Event.mk.injEq .. |>.mpr ⟨H3.pc,H3.sp,rfl,rfl⟩) rfl rfl
  let s5 := (put s4 8 (addr (cell a))).advancePC
  obtain ⟨step4,H5⟩ := logicalStep ha (s := s4) H4 8 (addr (cell a))
    (by decide) (by cases (shape a) <;> decide) (.addSubShift .W64 .ADD (r 8) (r 8) (r 1) .LSL 3) rfl (by
      have effect : e.prog.evalInst (.addSubShift .W64 .ADD (r 8) (r 8) (r 1) .LSL 3) s4 =
          (put s4 8 (get s4 8 + (get s4 1 <<< 3))).advancePC := by
        simp [Program.evalInst,execInstWithSvc,evalAddSub,State.writeReg,State.readReg,addWithCarry64_false_res] <;> rfl
      have pos : get s4 1 = addr a.pos := by rfl
      have shifted : addr a.pos <<< 3 = addr (a.pos*8) := by
        apply BitVec.eq_of_toNat_eq
        rw [BitVec.toNat_shiftLeft,BitVec.toNat_ofNat,Nat.mod_eq_of_lt he.bounds.2.1,Nat.shiftLeft_eq];rfl
      rw [effect,pos,shifted,show get s4 8 = addr (a.state+a.bals) from rfl,← BitVec.ofNat_add];rfl)
    (Event.mk.injEq .. |>.mpr ⟨H4.pc,H4.sp,rfl,rfl⟩) rfl rfl
  obtain ⟨step5,H6⟩ := readStep ha (s := s5) H5 11 8 0 (cell a)
    (by decide) (by cases (shape a) <;> decide) rfl (by
      have loc : get s5 8 = addr (cell a) := by rfl
      rw [loc,← BitVec.ofNat_add] <;> rfl)
    (fun j hj => by left;unfold Within;rw [← BitVec.ofNat_add,BitVec.toNat_ofNat,Nat.mod_eq_of_lt (by omega)];omega)
  have val5 : u64At s5.mem.read8 (cell a) = a.balance := by
    change u64At s0.mem.read8 _ = _
    rw [mem];exact he.balanceEq
  rw [val5] at step5 H6
  let s6 := (put s5 11 (addr (a.balance))).advancePC
  let s7 := (put s6 12 (addr (0x4000))).advancePC
  obtain ⟨step6,H7⟩ := logicalStep ha (s := s6) H6 12 (addr (0x4000))
    (by decide) (by cases (shape a) <;> decide) (movZ 12 0x4000) rfl (by rw [movZStep];rfl)
    (Event.mk.injEq .. |>.mpr ⟨H6.pc,H6.sp,rfl,rfl⟩) rfl rfl
  let s8 := (put s7 12 (addr (0x73594000))).advancePC
  obtain ⟨step7,H8⟩ := logicalStep ha (s := s7) H7 12 (addr (0x73594000))
    (by decide) (by cases (shape a) <;> decide) (.moveWide .W64 .MOVK (r 12) 0x7359 16) rfl (by
      have prev : s7.readReg64 (r 12) = addr 0x4000 := by change get s7 12 = _;simp (config := {decide := true}) only [s7,getNext,getPutSame] <;> rfl
      simp only [Program.evalInst,execInstWithSvc,execMoveWide,State.readReg,prev,State.writeReg] <;> rfl)
    (Event.mk.injEq .. |>.mpr ⟨H7.pc,H7.sp,rfl,rfl⟩) rfl rfl
  let s9 := (put s8 12 (addr (threshold))).advancePC
  obtain ⟨step8,H9⟩ := logicalStep ha (s := s8) H8 12 (addr (threshold))
    (by decide) (by cases (shape a) <;> decide) (.moveWide .W64 .MOVK (r 12) 7 32) rfl (by
      have prev : s8.readReg64 (r 12) = addr 0x73594000 := by change get s8 12 = _;simp (config := {decide := true}) only [s8,getNext,getPutSame] <;> rfl
      simp only [Program.evalInst,execInstWithSvc,execMoveWide,State.readReg,prev,State.writeReg] <;> rfl)
    (Event.mk.injEq .. |>.mpr ⟨H8.pc,H8.sp,rfl,rfl⟩) rfl rfl
  have rest := checkCap he ha _ H9 (by simp (config := {decide := true}) only [s9, s8, s7, s6, s5, s4, s3, s2, s1, getNext, getPc, getPS, getPutOther, getPutSame, x0] <;> rfl) (by simp (config := {decide := true}) only [s9, s8, s7, s6, s5, s4, s3, s2, s1, getNext, getPc, getPS, getPutOther, getPutSame] <;> rfl) (by simp (config := {decide := true}) only [s9, s8, s7, s6, s5, s4, s3, s2, s1, getNext, getPc, getPS, getPutOther, getPutSame] <;> rfl) (by simp (config := {decide := true}) only [s9, s8, s7, s6, s5, s4, s3, s2, s1, getNext, getPc, getPS, getPutOther, getPutSame] <;> rfl) (by simp (config := {decide := true}) only [s9, s8, s7, s6, s5, s4, s3, s2, s1, getNext, getPc, getPS, getPutOther, getPutSame] <;> rfl) (by simp (config := {decide := true}) only [s9, s8, s7, s6, s5, s4, s3, s2, s1, getNext, getPc, getPS, getPutOther, getPutSame] <;> rfl) mem
  obtain ⟨f,walk,post⟩ := rest
  exact ⟨f,step0 _ _ (step1 _ _ (step2 _ _ (step3 _ _ (step4 _ _ (step5 _ _ (step6 _ _ (step7 _ _ (step8 _ _ (walk))))))))),post⟩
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
  have idx (j : Nat) (hj : j < 8) : Readable a (addr a.index + addr j) := by
    rw [← BitVec.ofNat_add]
    exact .inr (addrIn he.indexFit hj)
  have rd (p : Nat) (lo : a.state ≤ p) (hi : p+8 ≤ a.state+a.extent) (j : Nat) (hj : j < 8) :
      Readable a (addr p + addr j) := by
    left
    unfold Within
    rw [← BitVec.ofNat_add,BitVec.toNat_ofNat,Nat.mod_eq_of_lt (by omega)]
    omega
  have done (ok : Good a) : Safe e a (commitLog e a) 42 := by
    have := he.space ok
    have data (i : Nat) (hi : i < 24) (j : Nat) (hj : j < 8) :
        Writable a (addr (dst a + 8 * i) + addr j) := by
      rw [← BitVec.ofNat_add]
      exact allowData ok hi (addrIn (by unfold Fits;omega) hj)
    have source (i : Nat) (hi : i < 10) := rd (src a+8*i) (by omega) (by omega)
    have cnt (j : Nat) (hj : j < 8) : Writable a (addr (base a+8) + addr j) := by
      rw [← BitVec.ofNat_add]
      exact allowCount ok (addrIn (by unfold Fits;omega) hj)
    have bal (j : Nat) (hj : j < 8) : Writable a (addr (cell a) + addr j) := by
      rw [← BitVec.ofNat_add]
      exact allowBalance ok (addrIn (by unfold Fits;omega) hj)
    have part : Safe e a (padLog e a) 17 := (((((((((((((((((nil.skip 72).skip 71).io 70 true (dst a+8*23) 8 (data 23 (by decide))).io 69 true (dst a+8*22) 8 (data 22 (by decide))).io 68 true (dst a+8*21) 8 (data 21 (by decide))).io 67 true (dst a+8*20) 8 (data 20 (by decide))).io 66 true (dst a+8*19) 8 (data 19 (by decide))).io 65 true (dst a+8*18) 8 (data 18 (by decide))).io 64 true (dst a+8*17) 8 (data 17 (by decide))).io 63 true (dst a+8*16) 8 (data 16 (by decide))).io 62 true (dst a+8*15) 8 (data 15 (by decide))).io 61 true (dst a+8*14) 8 (data 14 (by decide))).io 60 true (dst a+8*13) 8 (data 13 (by decide))).io 59 true (dst a+8*12) 8 (data 12 (by decide))).io 58 true (dst a+8*11) 8 (data 11 (by decide))).skip 57).io 56 true (dst a+8*10) 8 (data 10 (by decide)))
    have both : Safe e a (copyLog e a) 37 := ((((((((((((((((((((part.io 55 true (dst a + 8*9) 8 (data 9 (by decide))).io 54 false (src a + 8*9) 8 (source 9 (by decide))).io 53 true (dst a + 8*8) 8 (data 8 (by decide))).io 52 false (src a + 8*8) 8 (source 8 (by decide))).io 51 true (dst a + 8*7) 8 (data 7 (by decide))).io 50 false (src a + 8*7) 8 (source 7 (by decide))).io 49 true (dst a + 8*6) 8 (data 6 (by decide))).io 48 false (src a + 8*6) 8 (source 6 (by decide))).io 47 true (dst a + 8*5) 8 (data 5 (by decide))).io 46 false (src a + 8*5) 8 (source 5 (by decide))).io 45 true (dst a + 8*4) 8 (data 4 (by decide))).io 44 false (src a + 8*4) 8 (source 4 (by decide))).io 43 true (dst a + 8*3) 8 (data 3 (by decide))).io 42 false (src a + 8*3) 8 (source 3 (by decide))).io 41 true (dst a + 8*2) 8 (data 2 (by decide))).io 40 false (src a + 8*2) 8 (source 2 (by decide))).io 39 true (dst a + 8*1) 8 (data 1 (by decide))).io 38 false (src a + 8*1) 8 (source 1 (by decide))).io 37 true (dst a + 8*0) 8 (data 0 (by decide))).io 36 false (src a + 8*0) 8 (source 0 (by decide)))
    exact (((((both.skip 35).skip 34).io 33 true (cell a) 8 bal).io 32 true (base a+8) 8 cnt).skip 31)
  have changePrefix (hs : space a) : Safe e a (prefixLog e a) 51 := by
    have byte (j : Nat) (hj : j < 1) : Writable a (addr (credential a) + addr j) := by
      rw [← BitVec.ofNat_add]
      exact allowPrefix hs (addrIn (by unfold Fits credential;omega) hj)
    have rest : Safe e a (if threshold < a.balance then commitLog e a else [quiet e 29,quiet e 30]) 42 := by
      split
      · exact done ⟨by assumption,hs⟩
      · exact ((nil.skip 30).skip 29).raise (by decide)
    exact (((((((rest.skip 28).skip 27).io 26 true (credential a) 1 byte).skip 25).skip 24).skip 23).io 22 false (valRef a) 8 (rd (valRef a) (by omega) (by omega))).raise (by decide)
  have check (cap : a.count >>> (shape a).bits = 0) : Safe e a (roomLog e a) 58 := by
    have rest : Safe e a (if 192 ≤ room a then prefixLog e a else [quiet e 20,quiet e 21]) 51 := by
      split
      · next fit => exact changePrefix ((enough he).mpr ⟨cap,fit⟩)
      · exact ((nil.skip 21).skip 20).raise (by decide)
    exact (((((rest.skip 19).skip 18).skip 17).skip 16).skip 15).raise (by decide)
  have body : Safe e a (capLog e a) 64 := by
    have rest : Safe e a (if a.count >>> (shape a).bits = 0 then roomLog e a else [quiet e 20,quiet e 21]) 58 := by
      split
      · exact check (by assumption)
      · exact ((nil.skip 21).skip 20).raise (by decide)
    exact ((((((rest.skip 14).skip 13).io 12 false (base a+16) 8 (rd (base a+16) (by omega) (by omega))).io 11 false (base a+8) 8 (rd (base a+8) (by omega) (by omega))).io 10 false (base a) 8 (rd (base a) (by omega) (by omega))).skip 9)
  exact (((((((((body.skip 8).skip 7).skip 6).io 5 false (cell a) 8 (rd (cell a) (by omega) (by omega))).skip 4).skip 3).io 2 false (header a) 8 (rd (header a) (by omega) (by omega))).skip 1).io 0 false (a.index) 8 idx).raise (by unfold stepBound;decide)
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
  simp only [footprint,capLog,roomLog,prefixLog,commitLog,copyLog,padLog,octetLog,readLog,writeLog,quiet,pcAt,hp.1,hp.2.2.2.2.2.1]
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

abbrev ControlTrace := Lantern.Reference.SwitchToCompoundingValidator.ControlTrace machine controlExecution

theorem controlTrace : ControlTrace := by
  intro e₁ e₂ m₁ m₂ a f₁ f₂ pcs₁ pcs₂ he₁ he₂ ha₁ ha₂ hp hm ex₁ ex₂
  obtain ⟨_, hw₁, _⟩ := execution e₁ m₁ a he₁ ha₁
  obtain ⟨_, hw₂, _⟩ := execution e₂ m₂ a he₂ ha₂
  obtain ⟨t₁, hx₁, rfl⟩ := ex₁
  obtain ⟨t₂, hx₂, rfl⟩ := ex₂
  rw [(DWalk.unique hx₁ hw₁).2, (DWalk.unique hx₂ hw₂).2]
  exact congrArg (List.map Event.pc) (sameLog he₁ hp hm)
private def sampleArgs : Args := ⟨.minimal,.electra,0x2000000,0x2010000,0x8000,0x4000,0x4080,1,0x4100,0,0x8000,0,0⟩
private def sampleBase : Lantern.Reference.Address := 0x37b040
private def sampleProg : Program := .ofWords sampleBase (words .minimalE).toList
private def sampleData (p : Lantern.Reference.Address) : BitVec 8 :=
  if p = 0x2000001 then 128 else
  if p = 0x2001129 then 64 else
  if p = 0x2001130 then 1 else
  if p = 0x2001138 then 128 else
  if p = 0x2001139 then 64 else
  if p = 0x2001140 then 1 else
  if p = 0x20028b9 then 65 else
  if p = 0x20028c9 then 128 else
  0
private def sampleMem : Arm64.Memory := {
  cells := fun p => if sampleBase.toNat ≤ p.toNat ∧ p.toNat < sampleBase.toNat + 292 then
    some (some Perm.rx, (sampleProg).code[(p - sampleBase).toNat]!)
    else some (some Perm.rw, sampleData p)
}
private def sampleEnv : Env := {
  state := {
    pc := sampleBase
    sp := 0x3000000
    regs := (RegFile.empty.write 0 (addr sampleArgs.state)).write 1 (addr sampleArgs.index)
    mem := (sampleMem)
    status := .Running
  }
  prog := (sampleProg)
  base := sampleBase
  textBytes := 292
  calleeName := fun _ => ""
  mkEvent := event
  stackBytes := 0
  entryOffset := 0
}

private theorem sampleLoaded : (sampleProg).CodeLoaded (sampleMem) := by
  unfold Program.CodeLoaded
  refine ⟨by decide, by decide, ?_⟩
  intro i hi
  change i < 292 at hi
  have hp : (sampleBase + addr i).toNat = 0x37b040 + i := by
    rw [BitVec.toNat_add, BitVec.toNat_ofNat, show sampleBase.toNat = 0x37b040 from rfl,
      Nat.mod_eq_of_lt (by omega : i < 2 ^ 64), Nat.mod_eq_of_lt (by omega)]
  have hi' : (sampleBase + addr i - sampleBase).toNat = i := by
    rw [show sampleBase + addr i - sampleBase = addr i by bv_omega]
    rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]
  have hc : (sampleMem).cells (sampleBase + addr i) = some (some Perm.rx, (sampleProg).code[i]) := by
    simp only [sampleMem, hp, show sampleBase.toNat = 0x37b040 from rfl, hi']
    rw [ite_eq_left (by omega : 0x37b040 ≤ 0x37b040 + i ∧ 0x37b040 + i < 0x37b040 + 292),
      getElem!_pos (sampleProg).code i hi]
  change (sampleMem).read8 (sampleBase + addr i) = _ ∧ (sampleMem).perm (sampleBase + addr i) = some Perm.rx ∧
    (sampleMem).isLazyFree (sampleBase + addr i) = false
  simp [Arm64.Memory.read8, Arm64.Memory.perm, Arm64.Memory.isLazyFree, hc] <;> exact ⟨rfl, rfl⟩

private theorem samplePerm (q : Lantern.Reference.Address) (hq : 0x37b040 + 292 ≤ q.toNat) :
    (sampleMem).canRead q 1 = true ∧ (sampleMem).canWrite q 1 = true := by
  have hc : (sampleMem).cells q = some (some Perm.rw, sampleData q) := by
    change (if 0x37b040 ≤ q.toNat ∧ q.toNat < 0x37b040 + 292 then _ else _) = _
    rw [ite_eq_right (by omega : ¬(0x37b040 ≤ q.toNat ∧ q.toNat < 0x37b040 + 292))]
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
      | 0 | 1 => rfl
      | _ + 2 => change _ < 2 at hi; omega
    · intro q hq
      change 0x3000000 - 0 ≤ q.toNat ∧ q.toNat < 0x3000000 at hq
      omega
    · intro q hq h
      change Writable sampleArgs q at hq
      have hw := written ent hq
      change 0x2000000 ≤ q.toNat ∧ q.toNat < 0x2000000 + 0x8000 at hw
      change 0x37b040 ≤ q.toNat ∧ q.toNat < 0x37b040 + 292 at h
      omega
    · intro q hq
      change 0x3000000 - 0 ≤ q.toNat ∧ q.toNat < 0x3000000 at hq
      omega
    · intro q hq
      change Within 0x2000000 0x8000 q ∨ Within 0x2010000 8 q at hq
      unfold Within at hq
      exact ((samplePerm) q (by omega)).1
    · intro q hq
      change Writable sampleArgs q at hq
      have hw := written ent hq
      change 0x2000000 ≤ q.toNat ∧ q.toNat < 0x2000000 + 0x8000 at hw
      exact (samplePerm) q (by omega)

end Lantern.Proofs.ARM64.lantern_switch_to_compounding_validator

namespace Lantern.ARM64.lantern_switch_to_compounding_validator

abbrev machine := Lantern.Proofs.ARM64.lantern_switch_to_compounding_validator.machine
abbrev stepBound := Lantern.Proofs.ARM64.lantern_switch_to_compounding_validator.stepBound

theorem equal : Lantern.Reference.SwitchToCompoundingValidator.spec.Equal .arm64 stepBound machine :=
  Lantern.Proofs.ARM64.lantern_switch_to_compounding_validator.equal

theorem publicTrace : Lantern.Reference.SwitchToCompoundingValidator.spec.PublicTrace machine :=
  Lantern.Proofs.ARM64.lantern_switch_to_compounding_validator.publicTrace

theorem nonVacuity : ∃ e m a, Lantern.Reference.SwitchToCompoundingValidator.spec.entry m a ∧ machine.admissible e m a :=
  Lantern.Proofs.ARM64.lantern_switch_to_compounding_validator.nonVacuity

theorem controlTrace : Lantern.Proofs.ARM64.lantern_switch_to_compounding_validator.ControlTrace :=
  Lantern.Proofs.ARM64.lantern_switch_to_compounding_validator.controlTrace

end Lantern.ARM64.lantern_switch_to_compounding_validator
