import LanternProofs.ARM64.lantern_seen_size.TailOps
import LanternProofs.ARM64.lantern_store_size.Execution
import LanternReference.GetMaxPayloadGasLimit
import LanternProofs.SetOrAppendList
import LanternModels.ARM64.lantern_set_or_append_listImage
import LanternProofs.ARM64.lantern_app_store_slot.Loop

namespace Lantern.Proofs.ARM64.lantern_set_or_append_list

open Arm64 Lantern.Contract Lantern.Models Lantern.Models.ARM64
open Lantern.Reference Lantern.Reference.SetOrAppendList
open Lantern.Proofs.ARM64.Contract Lantern.Proofs.ARM64.Helpers Lantern.Proofs.ARM64.Helpers.Mem
open Lantern.Proofs.ARM64.lantern_app_store_slot
  (r get put load movZ regOp retInst event loadStep movZStep immOp subResult cmpStep subC subZ addRegStep subRegStep retStep
    getPutSame getPutOther getNext getPc pcAt advancePcAt pcForward)

set_option linter.unusedSimpArgs false
set_option maxHeartbeats 550000
set_option maxRecDepth 6144

private abbrev contract := spec

abbrev stepBound (_ : Lantern.Reference.Memory) (a : Args) := 40 + a.stride

def words (p : Bool) := if p then lantern_set_or_append_list.words0 else lantern_set_or_append_list.words1
def lengthOf (_ : Bool) := 38

private abbrev field (dst base : Nat) (off : BitVec 64) : Instr :=
  .ldr .W64 .X64 false (r dst) (.Offset (r base) off)

private abbrev publish (src : Reg) (base : Nat) (off : BitVec 64) : Instr :=
  .str .X64 src (.Offset (r base) off)
def instruction (p : Bool) : Nat → Instr
  | 0 => field 2 2 0
  | 1 => field 4 1 0
  | 2 => regOp .ADD (r 4) (r 0) (r 4)
  | 3 => field 5 4 0
  | 4 => field 6 4 8
  | 5 => field 7 1 16
  | 6 => .dataProc3 .W64 .MADD (r 8) (r 2) (r 7) .xzr
  | 7 => regOp .ADD (r 5) (r 5) (r 8)
  | 8 => regOp .SUBS .xzr (r 2) (r 6)
  | 9 => .bCond .NE 48
  | 10 => if p then .moveWide .W64 .MOVZ (r 8) 256 32 else .moveWide .W64 .MOVN (r 8) 0 0
  | 11 => regOp .SUBS .xzr (r 2) (r 8)
  | 12 => .bCond .CS 96
  | 13 => field 8 1 8
  | 14 => regOp .ADD (r 8) (r 0) (r 8)
  | 15 => field 8 8 0
  | 16 => regOp .SUB (r 8) (r 8) (r 5)
  | 17 => regOp .SUBS .xzr (r 8) (r 7)
  | 18 => .bCond .CC 72
  | 19 => immOp .ADD 2 2 1
  | 20 => publish (r 2) 4 8
  | 21 => regOp .ADD (r 5) (r 0) (r 5)
  | 22 => .addSubImm .W64 .SUBS .xzr (r 7) 1 false
  | 23 => .bCond .EQ 36
  | 24 => field 8 3 0
  | 25 => publish (r 8) 5 0
  | 26 => immOp .ADD 3 3 8
  | 27 => immOp .ADD 5 5 8
  | 28 => immOp .SUBS 7 7 8
  | 29 => .bCond .NE (-20)
  | 30 => movZ 0 0
  | 31 => retInst
  | 32 => .ldr .W32 .B8 false (r 8) (.Offset (r 3) 0)
  | 33 => .str .B8 (r 8) (.Offset (r 5) 0)
  | 34 => movZ 0 0
  | 35 => retInst
  | 36 => movZ 0 1
  | 37 => retInst
  | _ => retInst

theorem decoded (p : Bool) (i : Fin (lengthOf p)) : decode (words p)[i.val]! = some (instruction p i.val) := by
  cases p <;> decide +revert

def program (e : Env) (p : Bool) : Program := .ofWords e.base (words p).toList

structure Image (e : Env) (p : Bool) : Prop where
  offset : e.entryOffset = 0
  size : e.textBytes = 4 * lengthOf p
  prog : e.prog = program e p
  mkEvent : e.mkEvent = event

def admitted (e : Env) (m : Lantern.Reference.Memory) (a : Args) : Prop :=
  Image e (capped a) ∧ Admissible (argsList a) 0 (spec.readable m a) (spec.writable m a) e m

def floatingState (s : State) := (s.vregs, s.fpsr)

def machine : Lantern.Contract.Machine Args where
  Env := Env
  Final := State
  admissible := admitted
  stack := stack
  exec := Exec
  returned e f := Returned e f ∧ floatingState f = floatingState e.state
  samePublic := SamePublic

private theorem fetch {e : Env} {p : Bool} (h : Image e p) {s : State}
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

private theorem codeAfterStore {e : Env} {p : Bool} (h : Image e p) {mem : Arm64.Memory} {out : Nat}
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

private theorem one {e : Env} {s t : State} {ev : Event} {p : Bool} {i : Fin (lengthOf p)}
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
    (hi : i < lengthOf (capped a)) (op : instruction (capped a) i = field dst base (addr off))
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
    (hi : i < lengthOf (capped a)) (op : Instr) (hw : instruction (capped a) i = op)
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
    (k : Nat) (src : Reg) (base off p n : Nat) (small : k < lengthOf (capped a)) (pc : b.pc = pcAt e k)
    (op : instruction (capped a) k = publish src base (addr off)) (ptr : get b base + addr off = addr p)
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
    {s : State} {k : Nat} (h : Ready e a k s) (src : Reg) (base off p n : Nat) (small : k < lengthOf (capped a))
    (op : instruction (capped a) k = publish src base (addr off))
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

private theorem single {e : Env} {s t : State} {ev : Event} {p : Bool} {k : Nat}
    (hi : Image e p) (hc : e.prog.CodeLoaded s.mem) (hr : s.status = .Running)
    (hp : s.pc = pcAt e k) (lim : k < lengthOf p) (op : Instr)
    (eq : instruction p k = op)
    (noRet : isReturn op = false) (noCall : isCall op = false)
    (step : e.prog.evalInst op s = t) (observed : event op s = ev) : Fragment e s t ev := by
  apply one (i := ⟨k,lim⟩) hi hc hr hp
  all_goals simp only [eq];assumption
private theorem finish30 {e : Env} {a : Args} {m : Lantern.Reference.Memory}
    (ha : admitted e m a) (b : State) (h : Ready e a 30 b)
    (ok : Post m a 0 b.mem.read8) : Runs e m a b [quiet e 30, quiet e 31] := by
  have pc := h.pc
  have loaded : e.prog.CodeLoaded b.mem := h.mem.loaded
  let d := (put b 0 0).advancePC
  let f := d.setPC (ret e)
  have pd : d.pc = pcAt e 31 := advancePcAt (s := put b 0 0) pc
  have saved (k : Nat) (lo : 18 ≤ k) (up : k ≤ 30) : get d k = get e.state k := by
    have same : get b k = get b k := rfl
    simp only [d,getNext,getPutOther _ _ _ _ (apartReg lo up (by decide : 0 < 18)),same]
    exact h.saved k lo up
  have last : e.prog.evalInst retInst d = f := by
    rw [retStep,saved 30 (by decide) (by decide)]
    rfl
  have fetched := fetch (s := d) (i := ⟨31,by cases capped a <;> decide⟩) ha.1 loaded pd
  rw [show instruction (capped a) 31 = retInst by cases capped a <;> rfl] at fetched
  have done := DWalk.last (s := d) (prog := e.prog) (mkEv := e.mkEvent) h.running
    fetched (by rfl) (by rw [last]; exact h.running)
  have obs : e.mkEvent retInst d = quiet e 31 := by
    rw [ha.1.mkEvent]
    exact Event.mk.injEq .. |>.mpr ⟨pd,h.sp,rfl,rfl⟩
  rw [last,obs] at done

  have third : Fragment e b d (quiet e 30) :=
    single ha.1 loaded h.running pc (by cases capped a <;> decide) (movZ 0 0)
      (by cases capped a <;> rfl) rfl rfl
      (movZStep e.prog b 0 0) (Event.mk.injEq .. |>.mpr ⟨pc,h.sp,rfl,rfl⟩)
  refine ⟨f,third _ _ done,⟨⟨⟨rfl,h.sp,?_,?_⟩,h.fp⟩,h.running,?_,?_⟩,?_⟩
  · intro j lo up
    exact saved j (by omega) (by omega)
  · exact saved 18 (by decide) (by decide)
  · exact h.mem.perm
  · exact h.mem.lazyOk
  · simp only [f,d,getPc,getNext,getPutSame _ 0 _ (by decide)]
    exact ok
private theorem finish34 {e : Env} {a : Args} {m : Lantern.Reference.Memory}
    (ha : admitted e m a) (b : State) (h : Ready e a 34 b)
    (ok : Post m a 0 b.mem.read8) : Runs e m a b [quiet e 34, quiet e 35] := by
  have pc := h.pc
  have loaded : e.prog.CodeLoaded b.mem := h.mem.loaded
  let d := (put b 0 0).advancePC
  let f := d.setPC (ret e)
  have pd : d.pc = pcAt e 35 := advancePcAt (s := put b 0 0) pc
  have saved (k : Nat) (lo : 18 ≤ k) (up : k ≤ 30) : get d k = get e.state k := by
    have same : get b k = get b k := rfl
    simp only [d,getNext,getPutOther _ _ _ _ (apartReg lo up (by decide : 0 < 18)),same]
    exact h.saved k lo up
  have last : e.prog.evalInst retInst d = f := by
    rw [retStep,saved 30 (by decide) (by decide)]
    rfl
  have fetched := fetch (s := d) (i := ⟨35,by cases capped a <;> decide⟩) ha.1 loaded pd
  rw [show instruction (capped a) 35 = retInst by cases capped a <;> rfl] at fetched
  have done := DWalk.last (s := d) (prog := e.prog) (mkEv := e.mkEvent) h.running
    fetched (by rfl) (by rw [last]; exact h.running)
  have obs : e.mkEvent retInst d = quiet e 35 := by
    rw [ha.1.mkEvent]
    exact Event.mk.injEq .. |>.mpr ⟨pd,h.sp,rfl,rfl⟩
  rw [last,obs] at done

  have third : Fragment e b d (quiet e 34) :=
    single ha.1 loaded h.running pc (by cases capped a <;> decide) (movZ 0 0)
      (by cases capped a <;> rfl) rfl rfl
      (movZStep e.prog b 0 0) (Event.mk.injEq .. |>.mpr ⟨pc,h.sp,rfl,rfl⟩)
  refine ⟨f,third _ _ done,⟨⟨⟨rfl,h.sp,?_,?_⟩,h.fp⟩,h.running,?_,?_⟩,?_⟩
  · intro j lo up
    exact saved j (by omega) (by omega)
  · exact saved 18 (by decide) (by decide)
  · exact h.mem.perm
  · exact h.mem.lazyOk
  · simp only [f,d,getPc,getNext,getPutSame _ 0 _ (by decide)]
    exact ok
private theorem finish36 {e : Env} {a : Args} {m : Lantern.Reference.Memory}
    (ha : admitted e m a) (b : State) (h : Ready e a 36 b)
    (ok : Post m a 1 b.mem.read8) : Runs e m a b [quiet e 36, quiet e 37] := by
  have pc := h.pc
  have loaded : e.prog.CodeLoaded b.mem := h.mem.loaded
  let d := (put b 0 1).advancePC
  let f := d.setPC (ret e)
  have pd : d.pc = pcAt e 37 := advancePcAt (s := put b 0 1) pc
  have saved (k : Nat) (lo : 18 ≤ k) (up : k ≤ 30) : get d k = get e.state k := by
    have same : get b k = get b k := rfl
    simp only [d,getNext,getPutOther _ _ _ _ (apartReg lo up (by decide : 0 < 18)),same]
    exact h.saved k lo up
  have last : e.prog.evalInst retInst d = f := by
    rw [retStep,saved 30 (by decide) (by decide)]
    rfl
  have fetched := fetch (s := d) (i := ⟨37,by cases capped a <;> decide⟩) ha.1 loaded pd
  rw [show instruction (capped a) 37 = retInst by cases capped a <;> rfl] at fetched
  have done := DWalk.last (s := d) (prog := e.prog) (mkEv := e.mkEvent) h.running
    fetched (by rfl) (by rw [last]; exact h.running)
  have obs : e.mkEvent retInst d = quiet e 37 := by
    rw [ha.1.mkEvent]
    exact Event.mk.injEq .. |>.mpr ⟨pd,h.sp,rfl,rfl⟩
  rw [last,obs] at done

  have third : Fragment e b d (quiet e 36) :=
    single ha.1 loaded h.running pc (by cases capped a <;> decide) (movZ 0 1)
      (by cases capped a <;> rfl) rfl rfl
      (movZStep e.prog b 0 1) (Event.mk.injEq .. |>.mpr ⟨pc,h.sp,rfl,rfl⟩)
  refine ⟨f,third _ _ done,⟨⟨⟨rfl,h.sp,?_,?_⟩,h.fp⟩,h.running,?_,?_⟩,?_⟩
  · intro j lo up
    exact saved j (by omega) (by omega)
  · exact saved 18 (by decide) (by decide)
  · exact h.mem.perm
  · exact h.mem.lazyOk
  · simp only [f,d,getPc,getNext,getPutSame _ 0 _ (by decide)]
    exact ok

def loopLog (e : Env) (a : Args) (j : Nat) : Nat → List Event
  | 0 => [quiet e 30,quiet e 31]
  | n+1 => readLog e 24 (a.value+j) :: writeLog e 25 (dst a+j) ::
      quiet e 26 :: quiet e 27 :: quiet e 28 :: quiet e 29 :: loopLog e a (j+8) n

private theorem copyLoop {e : Env} {a : Args} {m : Lantern.Reference.Memory}
    (he : Entry m a) (ha : admitted e m a) (ok : sufficient a)
    (n j : Nat) (lim : j+8*(n+1) = a.stride)
    (s24 : State) (H24 : Ready e a 24 s24)
    (pref : Filled m a j s24.mem.read8)
    (ptr : get s24 5 = addr (dst a+j))
    (src : get s24 3 = addr (a.value+j))
    (cnt : get s24 7 = addr (8*(n+1))) :
    Runs e m a s24 (loopLog e a j (n+1)) := by
  induction n using Nat.strongRecOn generalizing j s24 with
  | ind n ih =>
  rw [loopLog]
  have fit := he.valueFit
  have fits := he.dstFit ok
  have cap := he.bounds
  have endOK := he.enough ok
  obtain ⟨step24,H25⟩ := readStep ha (s := s24) H24 8 3 0 (a.value+j)
    (by decide) (by cases capped a <;> decide) rfl (by rw [src,BitVec.add_zero]) (by
      intro k hk
      right;right;right
      unfold Within
      unfold Fits at fit
      rw [← BitVec.ofNat_add,BitVec.toNat_ofNat,Nat.mod_eq_of_lt (by omega)]
      omega)
  let s25 := (put s24 8 (addr (u64At s24.mem.read8 (a.value+j)))).advancePC
  obtain ⟨s26,step25,H26,w,keep⟩ := storeNext ha (s := s25) H25 (r 8) 5 0 (dst a+j)
    (u64At s24.mem.read8 (a.value+j)) (by cases capped a <;> decide) rfl
    (by simp (config := {decide := true}) only [s25,getNext,getPutSame,getPutOther,ptr,BitVec.add_zero] <;> rfl)
    (by change get s25 8 = _;rfl)
    (SetOrAppendList.u64At_lt ..) (by unfold Fits at *;omega)
    (fun _ h => offsetWrite ok (by omega : j+8 ≤ a.stride) h)
  have next := pref.word he ok (by omega : j+8 ≤ a.stride)
    (w.holds.2.trans (pref.sourceWord he (by omega))) w.frame
  let s27 := (put s26 3 (addr (a.value+(j+8)))).advancePC
  obtain ⟨step26,H27⟩ := logicalStep ha (s := s26) H26 3 (addr (a.value+(j+8)))
    (by decide) (by cases capped a <;> decide) (immOp .ADD 3 3 8) rfl (by
      change (put s26 3 (AddWithCarry64 (get s26 3) 8 false).1).advancePC = _
      rw [addWithCarry64_false_res]
      have h : get s26 3 = addr (a.value+j) := by
        simp (config := {decide := true}) only [s25,getNext,getPutSame,getPutOther,keep,src] <;> rfl
      rw [h];simp only [addr,BitVec.ofNat_add,BitVec.add_assoc];rfl)
    (Event.mk.injEq .. |>.mpr ⟨H26.pc,H26.sp,rfl,rfl⟩) rfl rfl
  let s28 := (put s27 5 (addr (dst a+(j+8)))).advancePC
  obtain ⟨step27,H28⟩ := logicalStep ha (s := s27) H27 5 (addr (dst a+(j+8)))
    (by decide) (by cases capped a <;> decide) (immOp .ADD 5 5 8) rfl (by
      change (put s27 5 (AddWithCarry64 (get s27 5) 8 false).1).advancePC = _
      rw [addWithCarry64_false_res]
      have h : get s27 5 = addr (dst a+j) := by
        simp (config := {decide := true}) only [s27,s25,getNext,getPutSame,getPutOther,keep,ptr] <;> rfl
      rw [h];simp only [addr,BitVec.ofNat_add,BitVec.add_assoc];rfl)
    (Event.mk.injEq .. |>.mpr ⟨H27.pc,H27.sp,rfl,rfl⟩) rfl rfl
  have ctr : get s28 7 = addr (8*(n+1)) := by
    simp (config := {decide := true}) only [s28,s27,s25,getNext,getPutSame,getPutOther,keep,cnt] <;> rfl
  let flags := (AddWithCarry64 (get s28 7) (~~~8) true).2
  let s29 := ((put s28 7 (addr (8*n))).setPState flags).advancePC
  have step28 : Fragment e s28 s29 (quiet e 28) :=
    single ha.1 H28.mem.loaded H28.running H28.pc (by cases capped a <;> decide)
      (immOp .SUBS 7 7 8) rfl rfl rfl (by
        change ((put s28 7 (AddWithCarry64 (get s28 7) (~~~8) true).1).setPState flags).advancePC = _
        rw [subResult,ctr,Nat.mul_add,Nat.mul_one,show addr (8*n+8) = addr (8*n) + 8 by unfold addr;rw [BitVec.ofNat_add];rfl,BitVec.add_sub_cancel])
      (Event.mk.injEq .. |>.mpr ⟨H28.pc,H28.sp,rfl,rfl⟩)
  have H29 : Ready e a 29 s29 := by
    refine ⟨advancePcAt (s := (put s28 7 _).setPState _) H28.pc,H28.running,H28.mem,H28.sp,H28.fp,?_⟩
    intro k lo hi
    simp only [s29,getNext,getPS,getPutOther _ _ _ _ (apartReg lo hi (by decide : 7 < 18)),H28.saved k lo hi]
    exact H28.saved k lo hi
  have test : ConditionHolds .NE s29.pstate = decide (n ≠ 0) := by
    change (!flags.z) = _
    change (!ConditionHolds .EQ (AddWithCarry64 (get s28 7) (~~~8) true).2) = _
    rw [condEQ,ctr]
    apply Bool.eq_iff_iff.mpr
    simp only [Bool.not_eq_true',decide_eq_false_iff_not,decide_eq_true_eq]
    have bound : a.stride < 2^64 := by rw [← he.strideEq];exact SetOrAppendList.u64At_lt ..
    rw [← BitVec.toNat_inj,BitVec.toNat_ofNat,Nat.mod_eq_of_lt (by omega),show (8 : BitVec 64).toNat = 8 from rfl]
    omega
  have step29 : Fragment e s29
      (if n ≠ 0 then s29.setPC (s29.pc+(-20)) else s29.advancePC) (quiet e 29) :=
    single ha.1 H29.mem.loaded H29.running H29.pc (by cases capped a <;> decide) (.bCond .NE (-20))
      rfl rfl rfl (by
        change (if ConditionHolds .NE s29.pstate then s29.setPC (s29.pc+(-20)) else s29.advancePC) = _
        simp only [test,decide_eq_true_eq])
      (Event.mk.injEq .. |>.mpr ⟨H29.pc,H29.sp,rfl,rfl⟩)
  have rest : Runs e m a (if n ≠ 0 then s29.setPC (s29.pc+(-20)) else s29.advancePC)
      (loopLog e a (j+8) n) := by
    cases n with
    | zero =>
      rw [ite_eq_right (by decide),loopLog]
      rw [show j+8 = a.stride by omega] at next
      exact finish30 ha _ H29.follow (next.finish ok)
    | succ k =>
      rw [ite_eq_left (by omega)]
      apply ih k (by omega) (j+8) (by omega) _ (H29.jump (-20) (by decide)) next
      all_goals simp (config := {decide := true}) only [s29,s28,s27,getNext,getPS,getPc,getPutSame,getPutOther] <;> rfl
  obtain ⟨f,walk,post⟩ := rest
  exact ⟨f,step24 _ _ (step25 _ _ (step26 _ _ (step27 _ _ (step28 _ _ (step29 _ _ walk))))),post⟩
private theorem addrIn {x n i : Nat} (fit : Fits x n) (h : i < n) :
    Within x n (addr (x+i)) := by
  unfold Fits at fit
  unfold Within
  rw [BitVec.toNat_ofNat,Nat.mod_eq_of_lt (by omega)]
  omega
theorem codeAfterByte {e : Env} {p : Bool} (h : Image e p) {mem : Arm64.Memory} {out : Nat}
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
private theorem readByte (prog : Program) (s : State)
    (hc : s.mem.canRead (s.readReg64 (.gpr 3#5)) 1 = true) :
    prog.evalInst (.ldr .W32 .B8 false (.gpr 8#5) (.Offset (.gpr 3#5) 0#64)) s =
      (put s 8 ((s.mem.read8 (get s 3)).zeroExtend 64)).advancePC := by
  dsimp only [Program.evalInst,execInstWithSvc,execLdr,checkAddrSPAligned,
    checkRegSPAligned,AddrMode.baseReg,evalAddrMode,MemWidth.bytes,Arm64.Memory.readSized]
  simp only [BitVec.add_zero,hc,Bool.not_true,Bool.false_eq_true,ite_false]
  have eq (v : BitVec 8) : ((v.zeroExtend 64).truncate 32).zeroExtend 64 = v.zeroExtend 64 := by
    apply BitVec.eq_of_toNat_eq
    change (((v.setWidth 64).setWidth 32).setWidth 64).toNat = (v.setWidth 64).toNat
    simp only [BitVec.toNat_setWidth]
    omega
  change (put s 8 (((s.mem.read8 (get s 3)).zeroExtend 64).truncate 32 |>.zeroExtend 64)).advancePC = _
  rw [eq]

private theorem writeOctet (p : Program) (s : State)
    (hc : s.mem.canWrite (get s 5) 1 = true) :
    p.evalInst (.str .B8 (r 8) (.Offset (r 5) 0)) s =
      (s.setMem (s.mem.write8 (get s 5) ((get s 8).setWidth 8))).advancePC := by
  change s.mem.canWrite (s.readReg64 (.gpr 5#5)) 1 = true at hc
  simp [Program.evalInst,execInstWithSvc,execStr,checkAddrSPAligned,checkRegSPAligned,
    evalAddrMode,AddrMode.baseReg,MemWidth.bytes,Memory.writeSized,argReg,hc] <;> rfl

def byteLog (e : Env) (a : Args) := [octetLog e 32 false a.value,octetLog e 33 true (dst a),
    quiet e 34,quiet e 35]

private theorem copyByte {e : Env} {a : Args} {m : Lantern.Reference.Memory}
    (he : Entry m a) (ha : admitted e m a) (ok : sufficient a) (byte : a.stride = 1)
    (s : State) (h : Ready e a 32 s) (pref : Filled m a 0 s.mem.read8)
    (src : get s 3 = addr a.value) (ptr : get s 5 = addr (dst a)) :
    Runs e m a s (byteLog e a) := by
  let v := s.mem.read8 (addr a.value)
  let t := (put s 8 (v.zeroExtend 64)).advancePC
  let u := (t.setMem (s.mem.write8 (addr (dst a)) v)).advancePC
  have read : s.mem.canRead (get s 3) 1 = true := by
    rw [src]
    apply canRead_of_perm_mono h.mem.perm h.mem.lazyOk
    exact ha.2.readPerm _ (.inr (.inr (.inr (addrIn (i:=0) he.valueFit (by omega)))))
  have step32 : Fragment e s t (octetLog e 32 false a.value) := by
    apply single ha.1 h.mem.loaded h.running h.pc (by cases capped a <;> decide)
      (.ldr .W32 .B8 false (r 8) (.Offset (r 3) 0)) rfl rfl rfl
    · exact (readByte _ _ read).trans (by rw [src])
    · exact Event.mk.injEq .. |>.mpr ⟨h.pc,h.sp,
        congrArg (fun p => [DataAccess.mk false p 1]) (show get s 3 + 0#64 = _ by rw [BitVec.add_zero,src]),rfl⟩
  have ht : Ready e a 33 t := by
    refine ⟨advancePcAt (s := put s 8 _) h.pc,h.running,h.mem,h.sp,h.fp,?_⟩
    intro j lo hi
    rw [show get t j = get s j by simp only [t,getNext,getPutOther _ _ _ _ (apartReg lo hi (by decide : 8 < 18))]]
    exact h.saved j lo hi
  have base : get t 5 = addr (dst a) := by
    simp (config := {decide := true}) only [t,getNext,getPutOther,ptr] <;> rfl
  have df : Fits (dst a) 1 := by rw [← byte];exact he.dstFit ok
  have allow (q) (hq : Within (dst a) 1 q) : Writable a q := ⟨ok,.inr (by rw [byte];exact hq)⟩
  have wr : t.mem.canWrite (get t 5) 1 = true := by
    rw [base]
    simpa [Arm64.Memory.canWrite,Arm64.Memory.allPerm,ht.mem.perm] using
      (ha.2.writePerm _ (allow _ (addrIn (i:=0) df (by decide)))).2
  have step33 : Fragment e t u (octetLog e 33 true (dst a)) := by
    apply single ha.1 ht.mem.loaded ht.running ht.pc (by cases capped a <;> decide)
      (.str .B8 (r 8) (.Offset (r 5) 0)) rfl rfl rfl
    · rw [writeOctet _ _ wr,base,show get t 8 = v.zeroExtend 64 from rfl]
      have eq : (v.zeroExtend 64).setWidth 8 = v := by simp [BitVec.zeroExtend]
      rw [eq];rfl
    · exact Event.mk.injEq .. |>.mpr ⟨ht.pc,ht.sp,
        congrArg (fun p => [DataAccess.mk true p 1]) (show get t 5 + 0#64 = _ by rw [BitVec.add_zero,base]),rfl⟩
  have hu : Ready e a 34 u := by
    refine ⟨advancePcAt (s := t.setMem _) ht.pc,ht.running,
      ⟨codeAfterByte ha.1 df v (fun q hq => ha.2.dataApart q (allow q hq)) h.mem.loaded,?_,?_⟩,
      ht.sp,ht.fp,ht.saved⟩
    · intro q; exact (perm_write8 _ _ _ _).trans (h.mem.perm q)
    · intro q hq;exact isLazyFree_write8_false _ _ _ _ (h.mem.lazyOk q hq)
  have full : Filled m a 1 u.mem.read8 := by
    apply pref.more he ok (by omega : 0+1 ≤ a.stride)
    · intro j hj
      have z : j = 0 := by omega
      subst j
      exact (read8_write8_eq _ _ v).trans (pref.source he (by omega : 0 < a.stride))
    · intro q hq
      apply read8_write8_ne
      intro eq;apply hq;rw [eq];exact addrIn (i:=0) df (by decide)
  rw [← byte] at full
  obtain ⟨f,walk,post⟩ := finish34 ha u hu (full.finish ok)
  exact ⟨f,step32 _ _ (step33 _ _ walk),post⟩

def copyLog (e : Env) (a : Args) :=
  quiet e 21 :: quiet e 22 :: quiet e 23 ::
    (if a.stride = 1 then byteLog e a else loopLog e a 0 (a.stride/8))
def commitLog (e : Env) (a : Args) :=
  quiet e 19 :: writeLog e 20 (header a+8) :: copyLog e a
def missLog (e : Env) := [quiet e 36,quiet e 37]
def spaceLog (e : Env) (a : Args) :=
  readLog e 13 (a.part+8) :: quiet e 14 :: readLog e 15 (endRef a) :: quiet e 16 :: quiet e 17 :: quiet e 18 ::
    (if room a < a.stride then missLog e else commitLog e a)
def appendLog (e : Env) (a : Args) :=
  quiet e 10 :: quiet e 11 :: quiet e 12 ::
    (if bound (capped a) ≤ a.pos then missLog e else spaceLog e a)
def footprint (e : Env) (_ : Lantern.Reference.Memory) (a : Args) :=
  readLog e 0 (a.index) :: readLog e 1 (a.part) :: quiet e 2 :: readLog e 3 (header a) :: readLog e 4 (header a+8) :: readLog e 5 (a.part+16) :: quiet e 6 :: quiet e 7 :: quiet e 8 :: quiet e 9 ::
    (if a.pos ≠ a.count then copyLog e a else appendLog e a)

private theorem natEq (x y : Nat) (hx : x < 2^64) (hy : y < 2^64) :
    addr x = addr y ↔ x = y := by
  rw [← BitVec.toNat_inj,BitVec.toNat_ofNat,BitVec.toNat_ofNat,Nat.mod_eq_of_lt hx,Nat.mod_eq_of_lt hy]

private theorem copy {e : Env} {a : Args} {m : Lantern.Reference.Memory}
    (he : Entry m a) (ha : admitted e m a) (s21 : State) (H21 : Ready e a 21 s21)
    (x0 : get s21 0 = addr (a.state))
    (x3 : get s21 3 = addr (a.value))
    (x5 : get s21 5 = addr (offset a))
    (x7 : get s21 7 = addr (a.stride))
    (ok : sufficient a) (pref : Filled m a 0 s21.mem.read8) :
    Runs e m a s21 (copyLog e a) := by
  let s22 := (put s21 5 (addr (dst a))).advancePC
  obtain ⟨step21,H22⟩ := logicalStep ha (s := s21) H21 5 (addr (dst a))
    (by decide) (by cases capped a <;> decide) (regOp .ADD (r 5) (r 0) (r 5)) rfl (by rw [addRegStep,x0,x5,← BitVec.ofNat_add];rfl)
    (Event.mk.injEq .. |>.mpr ⟨H21.pc,H21.sp,rfl,rfl⟩) rfl rfl
  let s23 := (s22.setPState (AddWithCarry64 (addr (a.stride)) (~~~(addr (1))) true).2).advancePC
  have step22 : Fragment e s22 s23 (quiet e 22) :=
    single ha.1 H22.mem.loaded H22.running H22.pc (by cases capped a <;> decide)
      (.addSubImm .W64 .SUBS .xzr (r 7) 1 false) rfl rfl rfl (by
        change (s22.setPState (AddWithCarry64 (get s22 7) (~~~1) true).2).advancePC = _
        have r7 : get s22 7 = addr a.stride := by simp (config := {decide := true}) only [s22, getNext, getPc, getPS, getPutOther, getPutSame, x7] <;> rfl
        rw [r7];rfl) (Event.mk.injEq .. |>.mpr ⟨H22.pc,H22.sp,rfl,rfl⟩)
  have H23 : Ready e a 23 s23 := H22.flags _
  have width : a.stride < 2^64 := by rw [← he.strideEq];exact SetOrAppendList.u64At_lt ..
  have step23 : Fragment e s23 (if a.stride = 1 then s23.setPC (s23.pc+36) else s23.advancePC) (quiet e 23) :=
    single ha.1 H23.mem.loaded H23.running H23.pc (by cases capped a <;> decide)
      (.bCond .EQ 36) rfl rfl rfl (by
        change (if ConditionHolds .EQ (AddWithCarry64 (addr (a.stride)) (~~~(addr (1))) true).2 then
          s23.setPC (s23.pc+36) else s23.advancePC) = _
        simp only [condEQ,decide_eq_true_eq,natEq _ 1 width (by decide)])
      (Event.mk.injEq .. |>.mpr ⟨H23.pc,H23.sp,rfl,rfl⟩)
  have rest : Runs e m a (if a.stride = 1 then s23.setPC (s23.pc+36) else s23.advancePC)
      (if a.stride = 1 then byteLog e a else loopLog e a 0 (a.stride/8)) := by
    by_cases byte : a.stride = 1
    · rw [ite_eq_left byte,ite_eq_left byte]
      apply copyByte he ha ok byte _ (H23.jump 36 (by decide)) pref
      · simp (config := {decide := true}) only [s23, s22, getNext, getPc, getPS, getPutOther, getPutSame, x3] <;> rfl
      · simp (config := {decide := true}) only [s23, s22, getNext, getPc, getPS, getPutOther, getPutSame] <;> rfl
    rw [ite_eq_right byte,ite_eq_right byte]
    have words := he.shape.resolve_left byte
    generalize hn : a.stride/8 = size
    cases size with
    | zero => omega
    | succ n =>
      have hn' : 8*(n+1) = a.stride := by omega
      apply copyLoop he ha ok n 0 (by omega) _ H23.follow pref
      · simp (config := {decide := true}) only [s23, s22, getNext, getPc, getPS, getPutOther, getPutSame] <;> rfl
      · simp (config := {decide := true}) only [s23, s22, getNext, getPc, getPS, getPutOther, getPutSame, x3] <;> rfl
      · rw [hn'];simp (config := {decide := true}) only [s23, s22, getNext, getPc, getPS, getPutOther, getPutSame, x7] <;> rfl
  obtain ⟨f,walk,post⟩ := rest
  exact ⟨f,step21 _ _ (step22 _ _ (step23 _ _ (walk))),post⟩

private theorem commit {e : Env} {a : Args} {m : Lantern.Reference.Memory}
    (he : Entry m a) (ha : admitted e m a) (s19 : State) (H19 : Ready e a 19 s19)
    (x0 : get s19 0 = addr (a.state))
    (x3 : get s19 3 = addr (a.value))
    (x5 : get s19 5 = addr (offset a))
    (x7 : get s19 7 = addr (a.stride))
    (x2 : get s19 2 = addr (a.pos))
    (x4 : get s19 4 = addr (header a))
    (mem : s19.mem.read8 = m) (last : a.pos = a.count) (ok : sufficient a) :
    Runs e m a s19 (commitLog e a) := by
  let s20 := (put s19 2 (addr (a.count+1))).advancePC
  obtain ⟨step19,H20⟩ := logicalStep ha (s := s19) H19 2 (addr (a.count+1))
    (by decide) (by cases capped a <;> decide) (immOp .ADD 2 2 1) rfl (by
      change (put s19 2 (AddWithCarry64 (get s19 2) 1 false).1).advancePC = _
      rw [addWithCarry64_false_res,x2,last];simp only [addr,BitVec.ofNat_add];rfl)
    (Event.mk.injEq .. |>.mpr ⟨H19.pc,H19.sp,rfl,rfl⟩) rfl rfl
  have := he.bounds
  obtain ⟨s21,step20,H21,w,keep⟩ := storeNext ha (s := s20) H20 (r 2) 4 8 (header a+8) (a.count+1)
    (by cases capped a <;> decide) rfl (by
      have b : get s20 4 = addr (header a) := by simp (config := {decide := true}) only [s20, getNext, getPc, getPS, getPutOther, getPutSame, x4] <;> rfl
      rw [b,← BitVec.ofNat_add]) rfl (by omega) (by unfold Fits header;omega)
    (fun _ h => ⟨ok,.inl ⟨last,h⟩⟩)
  have mem20 : s20.mem.read8 = m := mem
  rw [mem20] at w
  have rest : Runs e m a s21 (copyLog e a) := by
    apply copy he ha _ H21
    · rw [keep];simp (config := {decide := true}) only [s20, getNext, getPc, getPS, getPutOther, getPutSame, x0] <;> rfl
    · rw [keep];simp (config := {decide := true}) only [s20, getNext, getPc, getPS, getPutOther, getPutSame, x3] <;> rfl
    · rw [keep];simp (config := {decide := true}) only [s20, getNext, getPc, getPS, getPutOther, getPutSame, x5] <;> rfl
    · rw [keep];simp (config := {decide := true}) only [s20, getNext, getPc, getPS, getPutOther, getPutSame, x7] <;> rfl
    · exact ok
    · exact appendStart ok last w
  obtain ⟨f,walk,post⟩ := rest
  exact ⟨f,step19 _ _ (step20 _ _ (walk)),post⟩

private theorem checkSpace {e : Env} {a : Args} {m : Lantern.Reference.Memory}
    (he : Entry m a) (ha : admitted e m a) (s13 : State) (H13 : Ready e a 13 s13)
    (x0 : get s13 0 = addr (a.state))
    (x3 : get s13 3 = addr (a.value))
    (x5 : get s13 5 = addr (offset a))
    (x7 : get s13 7 = addr (a.stride))
    (x2 : get s13 2 = addr (a.pos))
    (x4 : get s13 4 = addr (header a))
    (x1 : get s13 1 = addr (a.part))
    (mem : s13.mem.read8 = m) (last : a.pos = a.count) (lt : a.pos < bound (capped a)) :
    Runs e m a s13 (spaceLog e a) := by
  obtain ⟨step13,H14⟩ := readStep ha (s := s13) H13 8 1 8 (a.part+8)
    (by decide) (by cases capped a <;> decide) rfl (by
      have v : get s13 1 = addr (a.part) := by exact x1
      rw [v,← BitVec.ofNat_add] <;> rfl)
    (fun j hj => by right;left;rw [← BitVec.ofNat_add];rw [Nat.add_assoc];exact addrIn he.partFit (by omega))
  have val13 : u64At s13.mem.read8 (a.part+8) = a.nextField := by change u64At s13.mem.read8 _ = _;rw [mem];exact he.nextEq
  rw [val13] at step13 H14
  let s14 := (put s13 8 (addr (a.nextField))).advancePC
  let s15 := (put s14 8 (addr (endRef a))).advancePC
  obtain ⟨step14,H15⟩ := logicalStep ha (s := s14) H14 8 (addr (endRef a))
    (by decide) (by cases capped a <;> decide) (regOp .ADD (r 8) (r 0) (r 8)) rfl (by
      have src : get s14 0 = addr a.state := by simp (config := {decide := true}) only [s14, getNext, getPc, getPS, getPutOther, getPutSame, x0] <;> rfl
      rw [addRegStep,src];change (put s14 8 (addr a.state + addr a.nextField)).advancePC = _
      rw [← BitVec.ofNat_add];rfl)
    (Event.mk.injEq .. |>.mpr ⟨H14.pc,H14.sp,rfl,rfl⟩) rfl rfl
  obtain ⟨step15,H16⟩ := readStep ha (s := s15) H15 8 8 0 (endRef a)
    (by decide) (by cases capped a <;> decide) rfl (by
      have v : get s15 8 = addr (endRef a) := by rfl
      rw [v,← BitVec.ofNat_add] <;> rfl)
    (fun j hj => by left;have := he.bounds;unfold endRef;rw [← BitVec.ofNat_add];rw [Nat.add_assoc];exact addrIn he.stateFit (by omega))
  have val15 : u64At s15.mem.read8 (endRef a) = a.stop := by change u64At s13.mem.read8 _ = _;rw [mem];exact he.stopEq
  rw [val15] at step15 H16
  let s16 := (put s15 8 (addr (a.stop))).advancePC
  let s17 := (put s16 8 (addr (room a))).advancePC
  obtain ⟨step16,H17⟩ := logicalStep ha (s := s16) H16 8 (addr (room a))
    (by decide) (by cases capped a <;> decide) (regOp .SUB (r 8) (r 8) (r 5)) rfl (by
      have rhs : get s16 5 = addr (offset a) := by simp (config := {decide := true}) only [s16, s15, s14, getNext, getPc, getPS, getPutOther, getPutSame, x5] <;> rfl
      rw [subRegStep,rhs];change (put s16 8 (addr a.stop - addr (offset a))).advancePC = _
      rw [he.roomEq])
    (Event.mk.injEq .. |>.mpr ⟨H16.pc,H16.sp,rfl,rfl⟩) rfl rfl
  let s18 := (s17.setPState (AddWithCarry64 (addr (room a)) (~~~(addr (a.stride))) true).2).advancePC
  have step17 : Fragment e s17 s18 (quiet e 17) :=
    single ha.1 H17.mem.loaded H17.running H17.pc (by cases capped a <;> decide)
      (regOp .SUBS .xzr (r 8) (r 7)) rfl rfl rfl (by
        have lhs : get s17 8 = addr (room a) := by simp (config := {decide := true}) only [s17, s16, s15, s14, getNext, getPc, getPS, getPutOther, getPutSame] <;> rfl
        have rhs : get s17 7 = addr (a.stride) := by simp (config := {decide := true}) only [s17, s16, s15, s14, getNext, getPc, getPS, getPutOther, getPutSame, x7] <;> rfl
        rw [cmpStep,lhs,rhs]) (Event.mk.injEq .. |>.mpr ⟨H17.pc,H17.sp,rfl,rfl⟩)
  have H18 : Ready e a 18 s18 := H17.flags _
  have := he.bounds
  have rm : room a < 2^64 := by unfold room;omega
  have sz : a.stride < 2^64 := by rw [← he.strideEq];exact SetOrAppendList.u64At_lt ..
  have step18 : Fragment e s18 (if room a < a.stride then s18.setPC (s18.pc+72) else s18.advancePC) (quiet e 18) :=
    single ha.1 H18.mem.loaded H18.running H18.pc (by cases capped a <;> decide)
      (.bCond .CC 72) rfl rfl rfl (by
        change (if ConditionHolds .CC (AddWithCarry64 (addr (room a)) (~~~(addr (a.stride))) true).2 then
          s18.setPC (s18.pc+72) else s18.advancePC) = _
        simp only [condCC,decide_eq_true_eq,BitVec.lt_def,BitVec.toNat_ofNat,Nat.mod_eq_of_lt rm,Nat.mod_eq_of_lt sz])
      (Event.mk.injEq .. |>.mpr ⟨H18.pc,H18.sp,rfl,rfl⟩)
  have rest : Runs e m a (if room a < a.stride then s18.setPC (s18.pc+72) else s18.advancePC)
      (if room a < a.stride then missLog e else commitLog e a) := by
    by_cases bad : room a < a.stride
    · rw [ite_eq_left bad,ite_eq_left bad]
      apply finish36 ha _ (H18.jump 72 (by decide))
      exact failed (by unfold sufficient;omega) (congrFun mem)
    · rw [ite_eq_right bad,ite_eq_right bad]
      apply commit he ha _ H18.follow
      · simp (config := {decide := true}) only [s18, s17, s16, s15, s14, getNext, getPc, getPS, getPutOther, getPutSame, x0] <;> rfl
      · simp (config := {decide := true}) only [s18, s17, s16, s15, s14, getNext, getPc, getPS, getPutOther, getPutSame, x3] <;> rfl
      · simp (config := {decide := true}) only [s18, s17, s16, s15, s14, getNext, getPc, getPS, getPutOther, getPutSame, x5] <;> rfl
      · simp (config := {decide := true}) only [s18, s17, s16, s15, s14, getNext, getPc, getPS, getPutOther, getPutSame, x7] <;> rfl
      · simp (config := {decide := true}) only [s18, s17, s16, s15, s14, getNext, getPc, getPS, getPutOther, getPutSame, x2] <;> rfl
      · simp (config := {decide := true}) only [s18, s17, s16, s15, s14, getNext, getPc, getPS, getPutOther, getPutSame, x4] <;> rfl
      · exact mem
      · exact last
      · exact .inr ⟨lt,by omega⟩
  obtain ⟨f,walk,post⟩ := rest
  exact ⟨f,step13 _ _ (step14 _ _ (step15 _ _ (step16 _ _ (step17 _ _ (step18 _ _ (walk)))))),post⟩

private theorem checkBound {e : Env} {a : Args} {m : Lantern.Reference.Memory}
    (he : Entry m a) (ha : admitted e m a) (s10 : State) (H10 : Ready e a 10 s10)
    (x0 : get s10 0 = addr (a.state))
    (x3 : get s10 3 = addr (a.value))
    (x5 : get s10 5 = addr (offset a))
    (x7 : get s10 7 = addr (a.stride))
    (x2 : get s10 2 = addr (a.pos))
    (x4 : get s10 4 = addr (header a))
    (x1 : get s10 1 = addr (a.part))
    (mem : s10.mem.read8 = m) (last : a.pos = a.count) :
    Runs e m a s10 (appendLog e a) := by
  let s11 := (put s10 8 (addr (bound (capped a)))).advancePC
  obtain ⟨step10,H11⟩ := logicalStep ha (s := s10) H10 8 (addr (bound (capped a)))
    (by decide) (by cases capped a <;> decide) (if capped a then .moveWide .W64 .MOVZ (r 8) 256 32 else .moveWide .W64 .MOVN (r 8) 0 0) rfl (by cases capped a <;> rfl)
    (Event.mk.injEq .. |>.mpr ⟨H10.pc,H10.sp,by cases capped a <;> rfl,by cases capped a <;> rfl⟩) (by cases capped a <;> rfl) (by cases capped a <;> rfl)
  let s12 := (s11.setPState (AddWithCarry64 (addr (a.pos)) (~~~(addr (bound (capped a)))) true).2).advancePC
  have step11 : Fragment e s11 s12 (quiet e 11) :=
    single ha.1 H11.mem.loaded H11.running H11.pc (by cases capped a <;> decide)
      (regOp .SUBS .xzr (r 2) (r 8)) rfl rfl rfl (by
        have lhs : get s11 2 = addr (a.pos) := by simp (config := {decide := true}) only [s11, getNext, getPc, getPS, getPutOther, getPutSame, x2] <;> rfl
        have rhs : get s11 8 = addr (bound (capped a)) := by simp (config := {decide := true}) only [s11, getNext, getPc, getPS, getPutOther, getPutSame] <;> rfl
        rw [cmpStep,lhs,rhs]) (Event.mk.injEq .. |>.mpr ⟨H11.pc,H11.sp,rfl,rfl⟩)
  have H12 : Ready e a 12 s12 := H11.flags _
  have := he.bounds
  have posLim : a.pos < 2^64 := by omega
  have maxLim : bound (capped a) < 2^64 := by cases capped a <;> decide
  have step12 : Fragment e s12 (if bound (capped a) ≤ a.pos then s12.setPC (s12.pc+96) else s12.advancePC) (quiet e 12) :=
    single ha.1 H12.mem.loaded H12.running H12.pc (by cases capped a <;> decide)
      (.bCond .CS 96) rfl rfl rfl (by
        change (if ConditionHolds .CS (AddWithCarry64 (addr (a.pos)) (~~~(addr (bound (capped a)))) true).2 then
          s12.setPC (s12.pc+96) else s12.advancePC) = _
        simp only [ConditionHolds,subC,decide_eq_true_eq,BitVec.toNat_ofNat,Nat.mod_eq_of_lt posLim,Nat.mod_eq_of_lt maxLim])
      (Event.mk.injEq .. |>.mpr ⟨H12.pc,H12.sp,rfl,rfl⟩)
  have rest : Runs e m a (if bound (capped a) ≤ a.pos then s12.setPC (s12.pc+96) else s12.advancePC)
      (if bound (capped a) ≤ a.pos then missLog e else spaceLog e a) := by
    by_cases bad : bound (capped a) ≤ a.pos
    · rw [ite_eq_left bad,ite_eq_left bad]
      apply finish36 ha _ (H12.jump 96 (by decide))
      exact failed (by unfold sufficient;omega) (congrFun mem)
    · rw [ite_eq_right bad,ite_eq_right bad]
      apply checkSpace he ha _ H12.follow
      · simp (config := {decide := true}) only [s12, s11, getNext, getPc, getPS, getPutOther, getPutSame, x0] <;> rfl
      · simp (config := {decide := true}) only [s12, s11, getNext, getPc, getPS, getPutOther, getPutSame, x3] <;> rfl
      · simp (config := {decide := true}) only [s12, s11, getNext, getPc, getPS, getPutOther, getPutSame, x5] <;> rfl
      · simp (config := {decide := true}) only [s12, s11, getNext, getPc, getPS, getPutOther, getPutSame, x7] <;> rfl
      · simp (config := {decide := true}) only [s12, s11, getNext, getPc, getPS, getPutOther, getPutSame, x2] <;> rfl
      · simp (config := {decide := true}) only [s12, s11, getNext, getPc, getPS, getPutOther, getPutSame, x4] <;> rfl
      · simp (config := {decide := true}) only [s12, s11, getNext, getPc, getPS, getPutOther, getPutSame, x1] <;> rfl
      · exact mem
      · exact last
      · omega
  obtain ⟨f,walk,post⟩ := rest
  exact ⟨f,step10 _ _ (step11 _ _ (step12 _ _ (walk))),post⟩
theorem execution (e : Env) (m : Lantern.Reference.Memory) (a : Args)
    (he : Entry m a) (ha : admitted e m a) :
    Runs e m a e.state (footprint e m a) := by
  let s0 := e.state
  have H0 : Ready e a 0 s0 :=
    ⟨by simpa [s0,pcAt,ha.1.offset] using ha.2.pc,ha.2.running,
      ⟨ha.2.loaded,fun _ => rfl,fun _ h => h⟩,rfl,rfl,fun _ _ _ => rfl⟩
  have mem : s0.mem.read8 = m := funext ha.2.memory
  have x0 : get s0 0 = addr a.state := ha.2.argRegs 0 (by simp [argsList])
  have x1 : get s0 1 = addr a.part := ha.2.argRegs 1 (by simp [argsList])
  have x2 : get s0 2 = addr a.index := ha.2.argRegs 2 (by simp [argsList])
  have x3 : get s0 3 = addr a.value := ha.2.argRegs 3 (by simp [argsList])
  obtain ⟨step0,H1⟩ := readStep ha (s := s0) H0 2 2 0 (a.index)
    (by decide) (by cases capped a <;> decide) rfl (by
      have v : get s0 2 = addr (a.index) := by exact x2
      rw [v,← BitVec.ofNat_add] <;> rfl)
    (fun j hj => by rw [← BitVec.ofNat_add];exact .inr (.inr (.inl (addrIn he.indexFit hj))))
  have val0 : u64At s0.mem.read8 (a.index) = a.pos := by change u64At s0.mem.read8 _ = _;rw [mem];exact he.posEq
  rw [val0] at step0 H1
  let s1 := (put s0 2 (addr (a.pos))).advancePC
  obtain ⟨step1,H2⟩ := readStep ha (s := s1) H1 4 1 0 (a.part)
    (by decide) (by cases capped a <;> decide) rfl (by
      have v : get s1 1 = addr (a.part) := by simp (config := {decide := true}) only [s1, getNext, getPc, getPS, getPutOther, getPutSame, x1] <;> rfl
      rw [v,← BitVec.ofNat_add] <;> rfl)
    (fun j hj => by right;left;rw [← BitVec.ofNat_add];exact addrIn he.partFit (by omega))
  have val1 : u64At s1.mem.read8 (a.part) = a.field := by change u64At s0.mem.read8 _ = _;rw [mem];exact he.fieldEq
  rw [val1] at step1 H2
  let s2 := (put s1 4 (addr (a.field))).advancePC
  let s3 := (put s2 4 (addr (header a))).advancePC
  obtain ⟨step2,H3⟩ := logicalStep ha (s := s2) H2 4 (addr (header a))
    (by decide) (by cases capped a <;> decide) (regOp .ADD (r 4) (r 0) (r 4)) rfl (by
      have src : get s2 0 = addr a.state := by simp (config := {decide := true}) only [s2, s1, getNext, getPc, getPS, getPutOther, getPutSame, x0] <;> rfl
      rw [addRegStep,src];change (put s2 4 (addr a.state + addr a.field)).advancePC = _
      rw [← BitVec.ofNat_add];rfl)
    (Event.mk.injEq .. |>.mpr ⟨H2.pc,H2.sp,rfl,rfl⟩) rfl rfl
  obtain ⟨step3,H4⟩ := readStep ha (s := s3) H3 5 4 0 (header a)
    (by decide) (by cases capped a <;> decide) rfl (by
      have v : get s3 4 = addr (header a) := by rfl
      rw [v,← BitVec.ofNat_add] <;> rfl)
    (fun j hj => by left;have := he.bounds;unfold header;rw [← BitVec.ofNat_add];rw [Nat.add_assoc];exact addrIn he.stateFit (by omega))
  have val3 : u64At s3.mem.read8 (header a) = a.start := by change u64At s0.mem.read8 _ = _;rw [mem];exact he.startEq
  rw [val3] at step3 H4
  let s4 := (put s3 5 (addr (a.start))).advancePC
  obtain ⟨step4,H5⟩ := readStep ha (s := s4) H4 6 4 8 (header a+8)
    (by decide) (by cases capped a <;> decide) rfl (by
      have v : get s4 4 = addr (header a) := by rfl
      rw [v,← BitVec.ofNat_add] <;> rfl)
    (fun j hj => by left;have := he.bounds;unfold header;rw [← BitVec.ofNat_add];rw [Nat.add_assoc];rw [Nat.add_assoc];exact addrIn he.stateFit (by omega))
  have val4 : u64At s4.mem.read8 (header a+8) = a.count := by change u64At s0.mem.read8 _ = _;rw [mem];exact he.countEq
  rw [val4] at step4 H5
  let s5 := (put s4 6 (addr (a.count))).advancePC
  obtain ⟨step5,H6⟩ := readStep ha (s := s5) H5 7 1 16 (a.part+16)
    (by decide) (by cases capped a <;> decide) rfl (by
      have v : get s5 1 = addr (a.part) := by simp (config := {decide := true}) only [s5, s4, s3, s2, s1, getNext, getPc, getPS, getPutOther, getPutSame, x1] <;> rfl
      rw [v,← BitVec.ofNat_add] <;> rfl)
    (fun j hj => by right;left;rw [← BitVec.ofNat_add];rw [Nat.add_assoc];exact addrIn he.partFit (by omega))
  have val5 : u64At s5.mem.read8 (a.part+16) = a.stride := by change u64At s0.mem.read8 _ = _;rw [mem];exact he.strideEq
  rw [val5] at step5 H6
  let s6 := (put s5 7 (addr (a.stride))).advancePC
  let s7 := (put s6 8 (addr (a.pos*a.stride))).advancePC
  obtain ⟨step6,H7⟩ := logicalStep ha (s := s6) H6 8 (addr (a.pos*a.stride))
    (by decide) (by cases capped a <;> decide) (.dataProc3 .W64 .MADD (r 8) (r 2) (r 7) .xzr) rfl (by
      change (put s6 8 (0#64 + get s6 2 * get s6 7)).advancePC = _
      have pos : get s6 2 = addr a.pos := by simp (config := {decide := true}) only [s6, s5, s4, s3, s2, s1, getNext, getPc, getPS, getPutOther, getPutSame] <;> rfl
      rw [BitVec.zero_add,pos,show get s6 7 = addr a.stride from rfl,← BitVec.ofNat_mul])
    (Event.mk.injEq .. |>.mpr ⟨H6.pc,H6.sp,rfl,rfl⟩) rfl rfl
  let s8 := (put s7 5 (addr (offset a))).advancePC
  obtain ⟨step7,H8⟩ := logicalStep ha (s := s7) H7 5 (addr (offset a))
    (by decide) (by cases capped a <;> decide) (regOp .ADD (r 5) (r 5) (r 8)) rfl (by
      have src : get s7 5 = addr a.start := by simp (config := {decide := true}) only [s7, s6, s5, s4, s3, s2, s1, getNext, getPc, getPS, getPutOther, getPutSame] <;> rfl
      rw [addRegStep,src];change (put s7 5 (addr a.start + addr (a.pos*a.stride))).advancePC = _
      rw [← BitVec.ofNat_add];rfl)
    (Event.mk.injEq .. |>.mpr ⟨H7.pc,H7.sp,rfl,rfl⟩) rfl rfl
  let s9 := (s8.setPState (AddWithCarry64 (addr (a.pos)) (~~~(addr (a.count))) true).2).advancePC
  have step8 : Fragment e s8 s9 (quiet e 8) :=
    single ha.1 H8.mem.loaded H8.running H8.pc (by cases capped a <;> decide)
      (regOp .SUBS .xzr (r 2) (r 6)) rfl rfl rfl (by
        have lhs : get s8 2 = addr (a.pos) := by simp (config := {decide := true}) only [s8, s7, s6, s5, s4, s3, s2, s1, getNext, getPc, getPS, getPutOther, getPutSame] <;> rfl
        have rhs : get s8 6 = addr (a.count) := by simp (config := {decide := true}) only [s8, s7, s6, s5, s4, s3, s2, s1, getNext, getPc, getPS, getPutOther, getPutSame] <;> rfl
        rw [cmpStep,lhs,rhs]) (Event.mk.injEq .. |>.mpr ⟨H8.pc,H8.sp,rfl,rfl⟩)
  have H9 : Ready e a 9 s9 := H8.flags _
  have := he.bounds
  have posLim : a.pos < 2^64 := by have := he.position;omega
  have cntLim : a.count < 2^64 := by omega
  have zero : addr a.pos - addr a.count = 0 ↔ addr a.pos = addr a.count := by bv_omega
  have step9 : Fragment e s9 (if a.pos ≠ a.count then s9.setPC (s9.pc+48) else s9.advancePC) (quiet e 9) :=
    single ha.1 H9.mem.loaded H9.running H9.pc (by cases capped a <;> decide)
      (.bCond .NE 48) rfl rfl rfl (by
        change (if ConditionHolds .NE (AddWithCarry64 (addr (a.pos)) (~~~(addr (a.count))) true).2 then
          s9.setPC (s9.pc+48) else s9.advancePC) = _
        simp only [ConditionHolds,subZ,Bool.not_eq_true',beq_eq_false_iff_ne,ne_eq,zero,natEq _ _ posLim cntLim])
      (Event.mk.injEq .. |>.mpr ⟨H9.pc,H9.sp,rfl,rfl⟩)
  have rest : Runs e m a (if a.pos ≠ a.count then s9.setPC (s9.pc+48) else s9.advancePC)
      (if a.pos ≠ a.count then copyLog e a else appendLog e a) := by
    by_cases ne : a.pos ≠ a.count
    · rw [ite_eq_left ne,ite_eq_left ne]
      apply copy he ha _ (H9.jump 48 (by decide))
      · simp (config := {decide := true}) only [s9, s8, s7, s6, s5, s4, s3, s2, s1, getNext, getPc, getPS, getPutOther, getPutSame, x0] <;> rfl
      · simp (config := {decide := true}) only [s9, s8, s7, s6, s5, s4, s3, s2, s1, getNext, getPc, getPS, getPutOther, getPutSame, x3] <;> rfl
      · simp (config := {decide := true}) only [s9, s8, s7, s6, s5, s4, s3, s2, s1, getNext, getPc, getPS, getPutOther, getPutSame] <;> rfl
      · simp (config := {decide := true}) only [s9, s8, s7, s6, s5, s4, s3, s2, s1, getNext, getPc, getPS, getPutOther, getPutSame] <;> rfl
      · exact .inl ne
      · change Filled m a 0 s0.mem.read8;rw [mem];exact replaceStart he ne
    · rw [ite_eq_right ne,ite_eq_right ne]
      apply checkBound he ha _ H9.follow
      · simp (config := {decide := true}) only [s9, s8, s7, s6, s5, s4, s3, s2, s1, getNext, getPc, getPS, getPutOther, getPutSame, x0] <;> rfl
      · simp (config := {decide := true}) only [s9, s8, s7, s6, s5, s4, s3, s2, s1, getNext, getPc, getPS, getPutOther, getPutSame, x3] <;> rfl
      · simp (config := {decide := true}) only [s9, s8, s7, s6, s5, s4, s3, s2, s1, getNext, getPc, getPS, getPutOther, getPutSame] <;> rfl
      · simp (config := {decide := true}) only [s9, s8, s7, s6, s5, s4, s3, s2, s1, getNext, getPc, getPS, getPutOther, getPutSame] <;> rfl
      · simp (config := {decide := true}) only [s9, s8, s7, s6, s5, s4, s3, s2, s1, getNext, getPc, getPS, getPutOther, getPutSame, x2] <;> rfl
      · simp (config := {decide := true}) only [s9, s8, s7, s6, s5, s4, s3, s2, s1, getNext, getPc, getPS, getPutOther, getPutSame] <;> rfl
      · simp (config := {decide := true}) only [s9, s8, s7, s6, s5, s4, s3, s2, s1, getNext, getPc, getPS, getPutOther, getPutSame, x1] <;> rfl
      · exact mem
      · exact Classical.not_not.mp ne
  obtain ⟨f,walk,post⟩ := rest
  exact ⟨f,step0 _ _ (step1 _ _ (step2 _ _ (step3 _ _ (step4 _ _ (step5 _ _ (step6 _ _ (step7 _ _ (step8 _ _ (step9 _ _ (walk)))))))))),post⟩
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
  have src (j n : Nat) (lim : j+n ≤ a.stride) (i : Nat) (hi : i < n) :
      Readable a (addr (a.value+j) + addr i) := by
    right;right;right
    rw [← BitVec.ofNat_add,Nat.add_assoc]
    exact addrIn he.valueFit (by omega)
  have dest (ok : sufficient a) (j n : Nat) (lim : j+n ≤ a.stride) (i : Nat) (hi : i < n) :
      Writable a (addr (dst a+j) + addr i) := by
    rw [← BitVec.ofNat_add,Nat.add_assoc]
    exact ⟨ok,.inr (addrIn (he.dstFit ok) (by omega))⟩
  have cnt (ok : sufficient a) (last : a.pos = a.count) (i : Nat) (hi : i < 8) :
      Writable a (addr (header a+8) + addr i) := by
    rw [← BitVec.ofNat_add]
    have := he.bounds
    exact ⟨ok,.inl ⟨last,addrIn (by unfold Fits header;omega) hi⟩⟩
  have r0 (j : Nat) (hj : j < 8) : Readable a (addr (a.index) + addr j) := by rw [← BitVec.ofNat_add];exact .inr (.inr (.inl (addrIn he.indexFit hj)))
  have r1 (j : Nat) (hj : j < 8) : Readable a (addr (a.part) + addr j) := by right;left;rw [← BitVec.ofNat_add];exact addrIn he.partFit (by omega)
  have r3 (j : Nat) (hj : j < 8) : Readable a (addr (header a) + addr j) := by left;have := he.bounds;unfold header;rw [← BitVec.ofNat_add];rw [Nat.add_assoc];exact addrIn he.stateFit (by omega)
  have r4 (j : Nat) (hj : j < 8) : Readable a (addr (header a+8) + addr j) := by left;have := he.bounds;unfold header;rw [← BitVec.ofNat_add];rw [Nat.add_assoc];rw [Nat.add_assoc];exact addrIn he.stateFit (by omega)
  have r5 (j : Nat) (hj : j < 8) : Readable a (addr (a.part+16) + addr j) := by right;left;rw [← BitVec.ofNat_add];rw [Nat.add_assoc];exact addrIn he.partFit (by omega)
  have r13 (j : Nat) (hj : j < 8) : Readable a (addr (a.part+8) + addr j) := by right;left;rw [← BitVec.ofNat_add];rw [Nat.add_assoc];exact addrIn he.partFit (by omega)
  have r15 (j : Nat) (hj : j < 8) : Readable a (addr (endRef a) + addr j) := by left;have := he.bounds;unfold endRef;rw [← BitVec.ofNat_add];rw [Nat.add_assoc];exact addrIn he.stateFit (by omega)
  have copySafe (ok : sufficient a) : Safe e a (copyLog e a) (7+a.stride) := by
    have loop (j n : Nat) (lim : j+8*n ≤ a.stride) : Safe e a (loopLog e a j n) (2+6*n) := by
      induction n generalizing j with
      | zero => exact (nil.skip 31).skip 30
      | succ n ih =>
        have more := ((((ih (j+8) (by omega)).skip 29).skip 28).skip 27).skip 26
        exact ((more.io 25 true (dst a+j) 8 (dest ok j 8 (by omega))).io 24 false
          (a.value+j) 8 (src j 8 (by omega))).raise (by omega)
    unfold copyLog
    split
    · have byte := (((nil.skip 35).skip 34).io 33 true (dst a) 1 (dest ok 0 1 (by omega))).io 32 false
        a.value 1 (src 0 1 (by omega))
      exact (((byte.skip 23).skip 22).skip 21).raise (by omega)
    · exact ((((loop 0 (a.stride/8) (by omega)).skip 23).skip 22).skip 21).raise (by omega)
  have miss : Safe e a (missLog e) 2 := (nil.skip 37).skip 36
  have space (last : a.pos = a.count) (lt : a.pos < bound (capped a)) :
      Safe e a (spaceLog e a) (15+a.stride) := by
    unfold spaceLog
    split
    · exact ((((((miss.skip 18).skip 17).skip 16).io 15 false (endRef a) 8 r15).skip 14).io 13 false (a.part+8) 8 r13).raise (by omega)
    · have ok : sufficient a := .inr ⟨lt,by omega⟩
      have pub := (((copySafe ok).io 20 true (header a+8) 8 (cnt ok last)).skip 19)
      exact ((((((pub.skip 18).skip 17).skip 16).io 15 false (endRef a) 8 r15).skip 14).io 13 false (a.part+8) 8 r13).raise (by omega)
  have appendSafe (last : a.pos = a.count) : Safe e a (appendLog e a) (18+a.stride) := by
    unfold appendLog
    split
    · exact (((miss.skip 12).skip 11).skip 10).raise (by omega)
    · exact ((((space last (by omega)).skip 12).skip 11).skip 10).raise (by omega)
  unfold footprint stepBound
  split
  · exact (((((((((((copySafe (.inl (by assumption))).skip 9).skip 8).skip 7).skip 6).io 5 false (a.part+16) 8 r5).io 4 false (header a+8) 8 r4).io 3 false (header a) 8 r3).skip 2).io 1 false (a.part) 8 r1).io 0 false (a.index) 8 r0).raise (by omega)
  · exact (((((((((((appendSafe (by omega)).skip 9).skip 8).skip 7).skip 6).io 5 false (a.part+16) 8 r5).io 4 false (header a+8) 8 r4).io 3 false (header a) 8 r3).skip 2).io 1 false (a.part) 8 r1).io 0 false (a.index) 8 r0).raise (by omega)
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
  have loops (n j : Nat) : loopLog e₁ a j n = loopLog e₂ a j n := by
    induction n generalizing j <;> simp_all only [loopLog,readLog,writeLog,quiet,pcAt,hp.1,hp.2.2.2.2.2.1]
  simp only [footprint,copyLog,loops,byteLog,octetLog,appendLog,spaceLog,missLog,commitLog,
    readLog,writeLog,quiet,pcAt,hp.1,hp.2.2.2.2.2.1]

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

abbrev ControlTrace := Lantern.Reference.SetOrAppendList.ControlTrace machine controlExecution

theorem controlTrace : ControlTrace := by
  intro e₁ e₂ m₁ m₂ a f₁ f₂ pcs₁ pcs₂ he₁ he₂ ha₁ ha₂ hp hm ex₁ ex₂
  obtain ⟨_, hw₁, _⟩ := execution e₁ m₁ a he₁ ha₁
  obtain ⟨_, hw₂, _⟩ := execution e₂ m₂ a he₂ ha₂
  obtain ⟨t₁, hx₁, rfl⟩ := ex₁
  obtain ⟨t₂, hx₂, rfl⟩ := ex₂
  rw [(DWalk.unique hx₁ hw₁).2, (DWalk.unique hx₂ hw₂).2]
  exact congrArg (List.map Event.pc) (sameLog he₁ hp hm)
private def sampleArgs : Args := ⟨0x2000000,0x2010000,0x2020000,0x2040000,.minimal,.phase0,0x8000,
  4392,4408,128,0x4000,0,0x8000,0⟩
private def sampleBase : Lantern.Reference.Address := 0x37b040
private def sampleProg : Program := .ofWords sampleBase (words true).toList
private def sampleData (p : Lantern.Reference.Address) : BitVec 8 :=
  if p = 0x2000001 ∨ p = 0x2001139 ∨ p = 0x2010010 then 128 else
  if p = 0x2001129 then 64 else if p = 0x2010000 then 40 else
  if p = 0x2010001 ∨ p = 0x2010009 then 17 else if p = 0x2010008 then 56 else 0
private def sampleMem : Arm64.Memory := {
  cells := fun p => if sampleBase.toNat ≤ p.toNat ∧ p.toNat < sampleBase.toNat + 152 then
    some (some Perm.rx, (sampleProg).code[(p - sampleBase).toNat]!)
    else some (some Perm.rw, sampleData p)
}
private def sampleEnv : Env := {
  state := {
    pc := sampleBase
    sp := 0x3000000
    regs := (((RegFile.empty.write 0 (addr sampleArgs.state)).write 1 (addr sampleArgs.part)).write 2 (addr sampleArgs.index)).write 3 (addr sampleArgs.value)
    mem := (sampleMem)
    status := .Running
  }
  prog := (sampleProg)
  base := sampleBase
  textBytes := 152
  calleeName := fun _ => ""
  mkEvent := event
  stackBytes := 0
  entryOffset := 0
}

private theorem sampleLoaded : (sampleProg).CodeLoaded (sampleMem) := by
  unfold Program.CodeLoaded
  refine ⟨by decide, by decide, ?_⟩
  intro i hi
  change i < 152 at hi
  have hp : (sampleBase + addr i).toNat = 0x37b040 + i := by
    rw [BitVec.toNat_add, BitVec.toNat_ofNat, show sampleBase.toNat = 0x37b040 from rfl,
      Nat.mod_eq_of_lt (by omega : i < 2 ^ 64), Nat.mod_eq_of_lt (by omega)]
  have hi' : (sampleBase + addr i - sampleBase).toNat = i := by
    rw [show sampleBase + addr i - sampleBase = addr i by bv_omega]
    rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]
  have hc : (sampleMem).cells (sampleBase + addr i) = some (some Perm.rx, (sampleProg).code[i]) := by
    simp only [sampleMem, hp, show sampleBase.toNat = 0x37b040 from rfl, hi']
    rw [ite_eq_left (by omega : 0x37b040 ≤ 0x37b040 + i ∧ 0x37b040 + i < 0x37b040 + 152),
      getElem!_pos (sampleProg).code i hi]
  change (sampleMem).read8 (sampleBase + addr i) = _ ∧ (sampleMem).perm (sampleBase + addr i) = some Perm.rx ∧
    (sampleMem).isLazyFree (sampleBase + addr i) = false
  simp [Arm64.Memory.read8, Arm64.Memory.perm, Arm64.Memory.isLazyFree, hc] <;> exact ⟨rfl, rfl⟩

private theorem samplePerm (q : Lantern.Reference.Address) (hq : 0x37b040 + 152 ≤ q.toNat) :
    (sampleMem).canRead q 1 = true ∧ (sampleMem).canWrite q 1 = true := by
  have hc : (sampleMem).cells q = some (some Perm.rw, sampleData q) := by
    change (if 0x37b040 ≤ q.toNat ∧ q.toNat < 0x37b040 + 152 then _ else _) = _
    rw [ite_eq_right (by omega : ¬(0x37b040 ≤ q.toNat ∧ q.toNat < 0x37b040 + 152))]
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
      | 0 | 1 | 2 | 3 => rfl
      | _ + 4 => change _ < 4 at hi; omega
    · intro q hq
      change 0x3000000 - 0 ≤ q.toNat ∧ q.toNat < 0x3000000 at hq
      omega
    · intro q hq h
      change Writable sampleArgs q at hq
      have hw := ent.written hq
      change 0x2000000 ≤ q.toNat ∧ q.toNat < 0x2000000 + 0x8000 at hw
      change 0x37b040 ≤ q.toNat ∧ q.toNat < 0x37b040 + 152 at h
      omega
    · intro q hq
      change 0x3000000 - 0 ≤ q.toNat ∧ q.toNat < 0x3000000 at hq
      omega
    · intro q hq
      change Within 0x2000000 0x8000 q ∨ Within 0x2010000 24 q ∨ Within 0x2020000 8 q ∨ Within 0x2040000 128 q at hq
      unfold Within at hq
      exact ((samplePerm) q (by omega)).1
    · intro q hq
      change Writable sampleArgs q at hq
      have hw := ent.written hq
      change 0x2000000 ≤ q.toNat ∧ q.toNat < 0x2000000 + 0x8000 at hw
      exact (samplePerm) q (by omega)

end Lantern.Proofs.ARM64.lantern_set_or_append_list

namespace Lantern.ARM64.lantern_set_or_append_list

abbrev machine := Lantern.Proofs.ARM64.lantern_set_or_append_list.machine
abbrev stepBound := Lantern.Proofs.ARM64.lantern_set_or_append_list.stepBound

theorem equal : Lantern.Reference.SetOrAppendList.spec.Equal .arm64 stepBound machine :=
  Lantern.Proofs.ARM64.lantern_set_or_append_list.equal

theorem publicTrace : Lantern.Reference.SetOrAppendList.spec.PublicTrace machine :=
  Lantern.Proofs.ARM64.lantern_set_or_append_list.publicTrace

theorem nonVacuity : ∃ e m a, Lantern.Reference.SetOrAppendList.spec.entry m a ∧ machine.admissible e m a :=
  Lantern.Proofs.ARM64.lantern_set_or_append_list.nonVacuity

theorem controlTrace : Lantern.Proofs.ARM64.lantern_set_or_append_list.ControlTrace :=
  Lantern.Proofs.ARM64.lantern_set_or_append_list.controlTrace

end Lantern.ARM64.lantern_set_or_append_list
