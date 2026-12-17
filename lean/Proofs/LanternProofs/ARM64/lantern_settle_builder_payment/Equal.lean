import LanternProofs.ARM64.lantern_seen_size.TailOps
import LanternProofs.ARM64.lantern_store_size.Execution
import LanternReference.GetMaxPayloadGasLimit
import LanternProofs.SettleBuilderPayment
import LanternModels.ARM64.lantern_settle_builder_paymentImage
import LanternProofs.ARM64.lantern_app_store_slot.Loop

namespace Lantern.Proofs.ARM64.lantern_settle_builder_payment

open Arm64 Lantern.Contract Lantern.Models Lantern.Models.ARM64
open Lantern.Reference Lantern.Reference.SettleBuilderPayment
open Lantern.Proofs.ARM64.Contract Lantern.Proofs.ARM64.Helpers Lantern.Proofs.ARM64.Helpers.Mem
open Lantern.Proofs.ARM64.lantern_app_store_slot
  (r get put load movZ regOp retInst event loadStep movZStep immOp subResult cmpStep subC subZ addRegStep subRegStep retStep
    getPutSame getPutOther getNext getPc pcAt advancePcAt pcForward)

set_option linter.unusedSimpArgs false
set_option maxHeartbeats 550000
set_option maxRecDepth 6144

private abbrev contract := spec

abbrev stepBound (_ : Lantern.Reference.Memory) (_ : Args) := 48

def words (p : Preset) := if p == .mainnet then lantern_settle_builder_payment.words0 else lantern_settle_builder_payment.words1
def lengthOf (_ : Preset) := 45

private abbrev field (dst base : Nat) (off : BitVec 64) : Instr :=
  .ldr .W64 .X64 false (r dst) (.Offset (r base) off)

private abbrev publish (src : Reg) (base : Nat) (off : BitVec 64) : Instr :=
  .str .X64 src (.Offset (r base) off)
private abbrev high (dst n : Nat) : Instr :=
  .addSubImm .W64 .ADD (r dst) (r 0) (BitVec.ofNat 12 (n/4096)) true
def instruction (p : Preset) : Nat → Instr
  | 0 => field 2 1 0
  | 1 => .addSubImm .W64 .SUBS .xzr (r 2) (BitVec.ofNat 12 (limit p)) false
  | 2 => .bCond .CS 156
  | 3 => movZ 3 56
  | 4 => high 4 (payments p)
  | 5 => immOp .ADD 4 4 (BitVec.ofNat 12 (payments p%4096))
  | 6 => .dataProc3 .W64 .MADD (r 4) (r 2) (r 3) (r 4)
  | 7 => field 5 4 32
  | 8 => .cbz .W64 false (r 5) 96
  | 9 => high 1 (queue p)
  | 10 => immOp .ADD 1 1 (BitVec.ofNat 12 (queue p%4096))
  | 11 => field 2 1 8
  | 12 => field 3 1 0
  | 13 => movZ 5 40
  | 14 => .dataProc3 .W64 .MADD (r 3) (r 2) (r 5) (r 3)
  | 15 => field 6 1 16
  | 16 => regOp .SUB (r 6) (r 6) (r 3)
  | 17 => .addSubImm .W64 .SUBS .xzr (r 6) 40 false
  | 18 => .bCond .CC 100
  | 19 => immOp .ADD 2 2 1
  | 20 => publish (r 2) 1 8
  | 21 => regOp .ADD (r 3) (r 0) (r 3)
  | 22 => field 5 4 8
  | 23 => publish (r 5) 3 0
  | 24 => field 5 4 16
  | 25 => publish (r 5) 3 8
  | 26 => field 5 4 24
  | 27 => publish (r 5) 3 16
  | 28 => field 5 4 32
  | 29 => publish (r 5) 3 24
  | 30 => field 5 4 40
  | 31 => publish (r 5) 3 32
  | 32 => publish .xzr 4 0
  | 33 => publish .xzr 4 8
  | 34 => publish .xzr 4 16
  | 35 => publish .xzr 4 24
  | 36 => publish .xzr 4 32
  | 37 => publish .xzr 4 40
  | 38 => publish .xzr 4 48
  | 39 => movZ 0 0
  | 40 => retInst
  | 41 => movZ 0 70
  | 42 => retInst
  | 43 => movZ 0 1
  | 44 => retInst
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
private theorem finish39 {e : Env} {a : Args} {m : Lantern.Reference.Memory}
    (ha : admitted e m a) (b : State) (h : Ready e a 39 b)
    (ok : Post m a 0 b.mem.read8) : Runs e m a b [quiet e 39, quiet e 40] := by
  have pc := h.pc
  have loaded : e.prog.CodeLoaded b.mem := h.mem.loaded
  let d := (put b 0 0).advancePC
  let f := d.setPC (ret e)
  have pd : d.pc = pcAt e 40 := advancePcAt (s := put b 0 0) pc
  have saved (k : Nat) (lo : 18 ≤ k) (up : k ≤ 30) : get d k = get e.state k := by
    have same : get b k = get b k := rfl
    simp only [d,getNext,getPutOther _ _ _ _ (apartReg lo up (by decide : 0 < 18)),same]
    exact h.saved k lo up
  have last : e.prog.evalInst retInst d = f := by
    rw [retStep,saved 30 (by decide) (by decide)]
    rfl
  have fetched := fetch (s := d) (i := ⟨40,by cases a.preset <;> decide⟩) ha.1 loaded pd
  rw [show instruction a.preset 40 = retInst by cases a.preset <;> rfl] at fetched
  have done := DWalk.last (s := d) (prog := e.prog) (mkEv := e.mkEvent) h.running
    fetched (by rfl) (by rw [last]; exact h.running)
  have obs : e.mkEvent retInst d = quiet e 40 := by
    rw [ha.1.mkEvent]
    exact Event.mk.injEq .. |>.mpr ⟨pd,h.sp,rfl,rfl⟩
  rw [last,obs] at done

  have third : Fragment e b d (quiet e 39) :=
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
private theorem finish41 {e : Env} {a : Args} {m : Lantern.Reference.Memory}
    (ha : admitted e m a) (b : State) (h : Ready e a 41 b)
    (ok : Post m a 70 b.mem.read8) : Runs e m a b [quiet e 41, quiet e 42] := by
  have pc := h.pc
  have loaded : e.prog.CodeLoaded b.mem := h.mem.loaded
  let d := (put b 0 70).advancePC
  let f := d.setPC (ret e)
  have pd : d.pc = pcAt e 42 := advancePcAt (s := put b 0 70) pc
  have saved (k : Nat) (lo : 18 ≤ k) (up : k ≤ 30) : get d k = get e.state k := by
    have same : get b k = get b k := rfl
    simp only [d,getNext,getPutOther _ _ _ _ (apartReg lo up (by decide : 0 < 18)),same]
    exact h.saved k lo up
  have last : e.prog.evalInst retInst d = f := by
    rw [retStep,saved 30 (by decide) (by decide)]
    rfl
  have fetched := fetch (s := d) (i := ⟨42,by cases a.preset <;> decide⟩) ha.1 loaded pd
  rw [show instruction a.preset 42 = retInst by cases a.preset <;> rfl] at fetched
  have done := DWalk.last (s := d) (prog := e.prog) (mkEv := e.mkEvent) h.running
    fetched (by rfl) (by rw [last]; exact h.running)
  have obs : e.mkEvent retInst d = quiet e 42 := by
    rw [ha.1.mkEvent]
    exact Event.mk.injEq .. |>.mpr ⟨pd,h.sp,rfl,rfl⟩
  rw [last,obs] at done

  have third : Fragment e b d (quiet e 41) :=
    single ha.1 loaded h.running pc (by cases a.preset <;> decide) (movZ 0 70)
      (by cases a.preset <;> rfl) rfl rfl
      (movZStep e.prog b 0 70) (Event.mk.injEq .. |>.mpr ⟨pc,h.sp,rfl,rfl⟩)
  refine ⟨f,third _ _ done,⟨⟨⟨rfl,h.sp,?_,?_⟩,h.fp⟩,h.running,?_,?_⟩,?_⟩
  · intro j lo up
    exact saved j (by omega) (by omega)
  · exact saved 18 (by decide) (by decide)
  · exact h.mem.perm
  · exact h.mem.lazyOk
  · simp only [f,d,getPc,getNext,getPutSame _ 0 _ (by decide)]
    exact ok
private theorem finish43 {e : Env} {a : Args} {m : Lantern.Reference.Memory}
    (ha : admitted e m a) (b : State) (h : Ready e a 43 b)
    (ok : Post m a 1 b.mem.read8) : Runs e m a b [quiet e 43, quiet e 44] := by
  have pc := h.pc
  have loaded : e.prog.CodeLoaded b.mem := h.mem.loaded
  let d := (put b 0 1).advancePC
  let f := d.setPC (ret e)
  have pd : d.pc = pcAt e 44 := advancePcAt (s := put b 0 1) pc
  have saved (k : Nat) (lo : 18 ≤ k) (up : k ≤ 30) : get d k = get e.state k := by
    have same : get b k = get b k := rfl
    simp only [d,getNext,getPutOther _ _ _ _ (apartReg lo up (by decide : 0 < 18)),same]
    exact h.saved k lo up
  have last : e.prog.evalInst retInst d = f := by
    rw [retStep,saved 30 (by decide) (by decide)]
    rfl
  have fetched := fetch (s := d) (i := ⟨44,by cases a.preset <;> decide⟩) ha.1 loaded pd
  rw [show instruction a.preset 44 = retInst by cases a.preset <;> rfl] at fetched
  have done := DWalk.last (s := d) (prog := e.prog) (mkEv := e.mkEvent) h.running
    fetched (by rfl) (by rw [last]; exact h.running)
  have obs : e.mkEvent retInst d = quiet e 44 := by
    rw [ha.1.mkEvent]
    exact Event.mk.injEq .. |>.mpr ⟨pd,h.sp,rfl,rfl⟩
  rw [last,obs] at done

  have third : Fragment e b d (quiet e 43) :=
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
private theorem addrIn {x n i : Nat} (fit : Fits x n) (h : i < n) :
    Within x n (addr (x+i)) := by
  unfold Fits at fit
  unfold Within
  rw [BitVec.toNat_ofNat,Nat.mod_eq_of_lt (by omega)]
  omega
private theorem natEq (x y : Nat) (hx : x < 2^64) (hy : y < 2^64) :
    addr x = addr y ↔ x = y := by
  rw [← BitVec.toNat_inj,BitVec.toNat_ofNat,BitVec.toNat_ofNat,Nat.mod_eq_of_lt hx,Nat.mod_eq_of_lt hy]
def clearLog (e : Env) (a : Args) := writeLog e 32 (payment a + 8*0) :: writeLog e 33 (payment a + 8*1) :: writeLog e 34 (payment a + 8*2) :: writeLog e 35 (payment a + 8*3) :: writeLog e 36 (payment a + 8*4) :: writeLog e 37 (payment a + 8*5) :: writeLog e 38 (payment a + 8*6) :: quiet e 39 :: quiet e 40 :: []
def addLog (e : Env) (a : Args) := quiet e 19 :: writeLog e 20 (header a+8) :: quiet e 21 :: readLog e 22 (src a + 8*0) :: writeLog e 23 (dst a + 8*0) :: readLog e 24 (src a + 8*1) :: writeLog e 25 (dst a + 8*1) :: readLog e 26 (src a + 8*2) :: writeLog e 27 (dst a + 8*2) :: readLog e 28 (src a + 8*3) :: writeLog e 29 (dst a + 8*3) :: readLog e 30 (src a + 8*4) :: writeLog e 31 (dst a + 8*4) :: clearLog e a
def missLog (e : Env) := [quiet e 43,quiet e 44]
def checkLog (e : Env) (a : Args) := quiet e 9 :: quiet e 10 :: readLog e 11 (header a+8) :: readLog e 12 (header a) :: quiet e 13 :: quiet e 14 :: readLog e 15 (header a+16) :: quiet e 16 :: quiet e 17 :: quiet e 18 ::
  (if room a < 40 then missLog e else addLog e a)
def validLog (e : Env) (a : Args) := quiet e 3 :: quiet e 4 :: quiet e 5 :: quiet e 6 :: readLog e 7 (payment a+32) :: quiet e 8 ::
  (if a.amount = 0 then clearLog e a else checkLog e a)
def footprint (e : Env) (_ : Lantern.Reference.Memory) (a : Args) := readLog e 0 (a.index) :: quiet e 1 :: quiet e 2 ::
  (if limit a.preset ≤ a.pos then [quiet e 41,quiet e 42] else validLog e a)

private theorem clear {e : Env} {a : Args} {m : Lantern.Reference.Memory}
    (he : Entry m a) (ha : admitted e m a) (s32 : State) (H32 : Ready e a 32 s32)
    (x4 : get s32 4 = addr (payment a))
    (ok : Good a) (pref : Clearing m a 0 s32.mem.read8) :
    Runs e m a s32 (clearLog e a) := by
  have b := he.bounds
  have pay := he.valid ok.valid
  obtain ⟨s33,step32,H33,w32,keep32⟩ := storeNext ha (s := s32) H32 .xzr 4 0
    (payment a + 8*0) 0 (by cases a.preset <;> decide) rfl (by
      rw [x4,← BitVec.ofNat_add] <;> rfl)
    rfl (by decide) (by unfold Fits;omega) (fun _ q => ok.zero (i := 0) (by decide) q)
  have c1 := pref.next he ok (by decide) w32
  obtain ⟨s34,step33,H34,w33,keep33⟩ := storeNext ha (s := s33) H33 .xzr 4 8
    (payment a + 8*1) 0 (by cases a.preset <;> decide) rfl (by
      rw [keep32,x4,← BitVec.ofNat_add] <;> rfl)
    rfl (by decide) (by unfold Fits;omega) (fun _ q => ok.zero (i := 1) (by decide) q)
  have c2 := c1.next he ok (by decide) w33
  obtain ⟨s35,step34,H35,w34,keep34⟩ := storeNext ha (s := s34) H34 .xzr 4 16
    (payment a + 8*2) 0 (by cases a.preset <;> decide) rfl (by
      rw [keep33,keep32,x4,← BitVec.ofNat_add] <;> rfl)
    rfl (by decide) (by unfold Fits;omega) (fun _ q => ok.zero (i := 2) (by decide) q)
  have c3 := c2.next he ok (by decide) w34
  obtain ⟨s36,step35,H36,w35,keep35⟩ := storeNext ha (s := s35) H35 .xzr 4 24
    (payment a + 8*3) 0 (by cases a.preset <;> decide) rfl (by
      rw [keep34,keep33,keep32,x4,← BitVec.ofNat_add] <;> rfl)
    rfl (by decide) (by unfold Fits;omega) (fun _ q => ok.zero (i := 3) (by decide) q)
  have c4 := c3.next he ok (by decide) w35
  obtain ⟨s37,step36,H37,w36,keep36⟩ := storeNext ha (s := s36) H36 .xzr 4 32
    (payment a + 8*4) 0 (by cases a.preset <;> decide) rfl (by
      rw [keep35,keep34,keep33,keep32,x4,← BitVec.ofNat_add] <;> rfl)
    rfl (by decide) (by unfold Fits;omega) (fun _ q => ok.zero (i := 4) (by decide) q)
  have c5 := c4.next he ok (by decide) w36
  obtain ⟨s38,step37,H38,w37,keep37⟩ := storeNext ha (s := s37) H37 .xzr 4 40
    (payment a + 8*5) 0 (by cases a.preset <;> decide) rfl (by
      rw [keep36,keep35,keep34,keep33,keep32,x4,← BitVec.ofNat_add] <;> rfl)
    rfl (by decide) (by unfold Fits;omega) (fun _ q => ok.zero (i := 5) (by decide) q)
  have c6 := c5.next he ok (by decide) w37
  obtain ⟨s39,step38,H39,w38,keep38⟩ := storeNext ha (s := s38) H38 .xzr 4 48
    (payment a + 8*6) 0 (by cases a.preset <;> decide) rfl (by
      rw [keep37,keep36,keep35,keep34,keep33,keep32,x4,← BitVec.ofNat_add] <;> rfl)
    rfl (by decide) (by unfold Fits;omega) (fun _ q => ok.zero (i := 6) (by decide) q)
  have c7 := c6.next he ok (by decide) w38
  have rest := finish39 ha _ H39 (c7.finish he ok)
  obtain ⟨f,walk,post⟩ := rest
  exact ⟨f,step32 _ _ (step33 _ _ (step34 _ _ (step35 _ _ (step36 _ _ (step37 _ _ (step38 _ _ (walk))))))),post⟩

private theorem append {e : Env} {a : Args} {m : Lantern.Reference.Memory}
    (he : Entry m a) (ha : admitted e m a) (s19 : State) (H19 : Ready e a 19 s19)
    (x0 : get s19 0 = addr (a.state))
    (x1 : get s19 1 = addr (header a))
    (x2 : get s19 2 = addr (a.count))
    (x3 : get s19 3 = addr (offset a))
    (x4 : get s19 4 = addr (payment a))
    (mem : s19.mem.read8 = m) (ok : Good a) (positive : a.amount ≠ 0) :
    Runs e m a s19 (addLog e a) := by
  let s20 := (put s19 2 (addr (a.count+1))).advancePC
  obtain ⟨step19,H20⟩ := logicalStep ha (s := s19) H19 2 (addr (a.count+1))
    (by decide) (by cases a.preset <;> decide) (immOp .ADD 2 2 1) rfl (by
      change (put s19 2 (AddWithCarry64 (get s19 2) 1 false).1).advancePC = _
      rw [addWithCarry64_false_res,x2];simp only [addr,BitVec.ofNat_add];rfl)
    (Event.mk.injEq .. |>.mpr ⟨H19.pc,H19.sp,rfl,rfl⟩) rfl rfl
  have b := he.bounds
  have pay := he.valid ok.valid
  have space := he.space ok positive
  obtain ⟨s21,step20,H21,w20,keep20⟩ := storeNext ha (s := s20) H20 (r 2) 1 8 (header a+8) (a.count+1)
    (by cases a.preset <;> decide) rfl (by
      have loc : get s20 1 = addr (header a) := by simp (config := {decide := true}) only [s20, getNext, getPc, getPS, getPutOther, getPutSame, x1] <;> rfl
      rw [loc,← BitVec.ofNat_add]) rfl (by omega) (by unfold Fits;omega)
    (fun _ q => ok.count positive q)
  have mem20 : s20.mem.read8 = m := mem
  rw [mem20] at w20
  have a0 := startAdd ok positive w20
  let s22 := (put s21 3 (addr (dst a))).advancePC
  obtain ⟨step21,H22⟩ := logicalStep ha (s := s21) H21 3 (addr (dst a))
    (by decide) (by cases a.preset <;> decide) (regOp .ADD (r 3) (r 0) (r 3)) rfl (by
      have loc : get s21 3 = addr (offset a) := by rw [keep20];simp (config := {decide := true}) only [s20, getNext, getPc, getPS, getPutOther, getPutSame, x3] <;> rfl
      have st : get s21 0 = addr a.state := by rw [keep20];simp (config := {decide := true}) only [s20, getNext, getPc, getPS, getPutOther, getPutSame, x0] <;> rfl
      rw [addRegStep,st,loc,← BitVec.ofNat_add];rfl)
    (Event.mk.injEq .. |>.mpr ⟨H21.pc,H21.sp,rfl,rfl⟩) rfl rfl
  have p22 : get s22 4 = addr (payment a) := by simp (config := {decide := true}) only [s22, getNext, getPc, getPS, getPutOther, getPutSame, keep20, s20, x4] <;> rfl
  have d22 : get s22 3 = addr (dst a) := rfl
  obtain ⟨step22,H23⟩ := readStep ha (s := s22) H22 5 4 8 (src a + 8*0)
    (by decide) (by cases a.preset <;> decide) rfl (by
      have loc : get s22 4 = addr (payment a) := by exact p22
      rw [loc,← BitVec.ofNat_add] <;> unfold src <;> congr 1 <;> omega)
    (fun j hj => by left;unfold Within src;rw [← BitVec.ofNat_add,BitVec.toNat_ofNat,Nat.mod_eq_of_lt (by omega)];omega)
  let s23 := (put s22 5 (addr (u64At s22.mem.read8 (src a + 8*0)))).advancePC
  obtain ⟨s24,step23,H24,w23,keep23⟩ := storeNext ha (s := s23) H23 (r 5) 3 0
    (dst a + 8*0) (u64At s22.mem.read8 (src a + 8*0)) (by cases a.preset <;> decide) rfl (by
      have loc : get s23 3 = addr (dst a) := by simp (config := {decide := true}) only [s23, getNext, getPc, getPS, getPutOther, getPutSame, d22] <;> rfl
      rw [loc,← BitVec.ofNat_add] <;> rfl)
    rfl (SettleBuilderPayment.u64At_lt ..) (by unfold Fits;omega) (fun _ q => ok.data positive (i := 0) (by decide) q)
  have a1 := a0.next he ok positive (by decide) w23
  have p24 : get s24 4 = addr (payment a) := by rw [keep23];simp (config := {decide := true}) only [s23, getNext, getPc, getPS, getPutOther, getPutSame, p22] <;> rfl
  have d24 : get s24 3 = addr (dst a) := by rw [keep23];simp (config := {decide := true}) only [s23, getNext, getPc, getPS, getPutOther, getPutSame, d22] <;> rfl
  obtain ⟨step24,H25⟩ := readStep ha (s := s24) H24 5 4 16 (src a + 8*1)
    (by decide) (by cases a.preset <;> decide) rfl (by
      have loc : get s24 4 = addr (payment a) := by exact p24
      rw [loc,← BitVec.ofNat_add] <;> unfold src <;> congr 1 <;> omega)
    (fun j hj => by left;unfold Within src;rw [← BitVec.ofNat_add,BitVec.toNat_ofNat,Nat.mod_eq_of_lt (by omega)];omega)
  let s25 := (put s24 5 (addr (u64At s24.mem.read8 (src a + 8*1)))).advancePC
  obtain ⟨s26,step25,H26,w25,keep25⟩ := storeNext ha (s := s25) H25 (r 5) 3 8
    (dst a + 8*1) (u64At s24.mem.read8 (src a + 8*1)) (by cases a.preset <;> decide) rfl (by
      have loc : get s25 3 = addr (dst a) := by simp (config := {decide := true}) only [s25, getNext, getPc, getPS, getPutOther, getPutSame, d24] <;> rfl
      rw [loc,← BitVec.ofNat_add] <;> rfl)
    rfl (SettleBuilderPayment.u64At_lt ..) (by unfold Fits;omega) (fun _ q => ok.data positive (i := 1) (by decide) q)
  have a2 := a1.next he ok positive (by decide) w25
  have p26 : get s26 4 = addr (payment a) := by rw [keep25];simp (config := {decide := true}) only [s25, getNext, getPc, getPS, getPutOther, getPutSame, p24] <;> rfl
  have d26 : get s26 3 = addr (dst a) := by rw [keep25];simp (config := {decide := true}) only [s25, getNext, getPc, getPS, getPutOther, getPutSame, d24] <;> rfl
  obtain ⟨step26,H27⟩ := readStep ha (s := s26) H26 5 4 24 (src a + 8*2)
    (by decide) (by cases a.preset <;> decide) rfl (by
      have loc : get s26 4 = addr (payment a) := by exact p26
      rw [loc,← BitVec.ofNat_add] <;> unfold src <;> congr 1 <;> omega)
    (fun j hj => by left;unfold Within src;rw [← BitVec.ofNat_add,BitVec.toNat_ofNat,Nat.mod_eq_of_lt (by omega)];omega)
  let s27 := (put s26 5 (addr (u64At s26.mem.read8 (src a + 8*2)))).advancePC
  obtain ⟨s28,step27,H28,w27,keep27⟩ := storeNext ha (s := s27) H27 (r 5) 3 16
    (dst a + 8*2) (u64At s26.mem.read8 (src a + 8*2)) (by cases a.preset <;> decide) rfl (by
      have loc : get s27 3 = addr (dst a) := by simp (config := {decide := true}) only [s27, getNext, getPc, getPS, getPutOther, getPutSame, d26] <;> rfl
      rw [loc,← BitVec.ofNat_add] <;> rfl)
    rfl (SettleBuilderPayment.u64At_lt ..) (by unfold Fits;omega) (fun _ q => ok.data positive (i := 2) (by decide) q)
  have a3 := a2.next he ok positive (by decide) w27
  have p28 : get s28 4 = addr (payment a) := by rw [keep27];simp (config := {decide := true}) only [s27, getNext, getPc, getPS, getPutOther, getPutSame, p26] <;> rfl
  have d28 : get s28 3 = addr (dst a) := by rw [keep27];simp (config := {decide := true}) only [s27, getNext, getPc, getPS, getPutOther, getPutSame, d26] <;> rfl
  obtain ⟨step28,H29⟩ := readStep ha (s := s28) H28 5 4 32 (src a + 8*3)
    (by decide) (by cases a.preset <;> decide) rfl (by
      have loc : get s28 4 = addr (payment a) := by exact p28
      rw [loc,← BitVec.ofNat_add] <;> unfold src <;> congr 1 <;> omega)
    (fun j hj => by left;unfold Within src;rw [← BitVec.ofNat_add,BitVec.toNat_ofNat,Nat.mod_eq_of_lt (by omega)];omega)
  let s29 := (put s28 5 (addr (u64At s28.mem.read8 (src a + 8*3)))).advancePC
  obtain ⟨s30,step29,H30,w29,keep29⟩ := storeNext ha (s := s29) H29 (r 5) 3 24
    (dst a + 8*3) (u64At s28.mem.read8 (src a + 8*3)) (by cases a.preset <;> decide) rfl (by
      have loc : get s29 3 = addr (dst a) := by simp (config := {decide := true}) only [s29, getNext, getPc, getPS, getPutOther, getPutSame, d28] <;> rfl
      rw [loc,← BitVec.ofNat_add] <;> rfl)
    rfl (SettleBuilderPayment.u64At_lt ..) (by unfold Fits;omega) (fun _ q => ok.data positive (i := 3) (by decide) q)
  have a4 := a3.next he ok positive (by decide) w29
  have p30 : get s30 4 = addr (payment a) := by rw [keep29];simp (config := {decide := true}) only [s29, getNext, getPc, getPS, getPutOther, getPutSame, p28] <;> rfl
  have d30 : get s30 3 = addr (dst a) := by rw [keep29];simp (config := {decide := true}) only [s29, getNext, getPc, getPS, getPutOther, getPutSame, d28] <;> rfl
  obtain ⟨step30,H31⟩ := readStep ha (s := s30) H30 5 4 40 (src a + 8*4)
    (by decide) (by cases a.preset <;> decide) rfl (by
      have loc : get s30 4 = addr (payment a) := by exact p30
      rw [loc,← BitVec.ofNat_add] <;> unfold src <;> congr 1 <;> omega)
    (fun j hj => by left;unfold Within src;rw [← BitVec.ofNat_add,BitVec.toNat_ofNat,Nat.mod_eq_of_lt (by omega)];omega)
  let s31 := (put s30 5 (addr (u64At s30.mem.read8 (src a + 8*4)))).advancePC
  obtain ⟨s32,step31,H32,w31,keep31⟩ := storeNext ha (s := s31) H31 (r 5) 3 32
    (dst a + 8*4) (u64At s30.mem.read8 (src a + 8*4)) (by cases a.preset <;> decide) rfl (by
      have loc : get s31 3 = addr (dst a) := by simp (config := {decide := true}) only [s31, getNext, getPc, getPS, getPutOther, getPutSame, d30] <;> rfl
      rw [loc,← BitVec.ofNat_add] <;> rfl)
    rfl (SettleBuilderPayment.u64At_lt ..) (by unfold Fits;omega) (fun _ q => ok.data positive (i := 4) (by decide) q)
  have a5 := a4.next he ok positive (by decide) w31
  have p32 : get s32 4 = addr (payment a) := by rw [keep31];simp (config := {decide := true}) only [s31, getNext, getPc, getPS, getPutOther, getPutSame, p30] <;> rfl
  have rest := clear he ha _ H32 p32 ok a5.ready
  obtain ⟨f,walk,post⟩ := rest
  exact ⟨f,step19 _ _ (step20 _ _ (step21 _ _ (step22 _ _ (step23 _ _ (step24 _ _ (step25 _ _ (step26 _ _ (step27 _ _ (step28 _ _ (step29 _ _ (step30 _ _ (step31 _ _ (walk))))))))))))),post⟩

private theorem space {e : Env} {a : Args} {m : Lantern.Reference.Memory}
    (he : Entry m a) (ha : admitted e m a) (s9 : State) (H9 : Ready e a 9 s9)
    (x0 : get s9 0 = addr (a.state))
    (x4 : get s9 4 = addr (payment a))
    (mem : s9.mem.read8 = m) (valid : a.pos < limit a.preset) (positive : a.amount ≠ 0) :
    Runs e m a s9 (checkLog e a) := by
  have b := he.bounds
  let s10 := (put s9 1 (addr (a.state+queue a.preset/4096*4096))).advancePC
  obtain ⟨step9,H10⟩ := logicalStep ha (s := s9) H9 1 (addr (a.state+queue a.preset/4096*4096))
    (by decide) (by cases a.preset <;> decide) (high 1 (queue a.preset)) rfl (by
      have eq : ∀ p, e.prog.evalInst (high 1 (queue p)) s9 =
          (put s9 1 (get s9 0 + addr (queue p/4096*4096))).advancePC := by
        intro p; cases p <;> simp [Program.evalInst,execInstWithSvc,evalAddSub,State.writeReg,
          State.readReg,addWithCarry64_false_res] <;> rfl
      have state : get s9 0 = addr a.state := by exact x0
      rw [eq,state,← BitVec.ofNat_add])
    (Event.mk.injEq .. |>.mpr ⟨H9.pc,H9.sp,rfl,rfl⟩) rfl rfl
  let s11 := (put s10 1 (addr (header a))).advancePC
  obtain ⟨step10,H11⟩ := logicalStep ha (s := s10) H10 1 (addr (header a))
    (by decide) (by cases a.preset <;> decide) (immOp .ADD 1 1 (BitVec.ofNat 12 (queue a.preset%4096))) rfl (by
      have eq : ∀ p, e.prog.evalInst (immOp .ADD 1 1 (BitVec.ofNat 12 (queue p%4096))) s10 =
          (put s10 1 (get s10 1 + addr (queue p%4096))).advancePC := by
        intro p; cases p <;> simp [Program.evalInst,execInstWithSvc,evalAddSub,State.writeReg,
          State.readReg,addWithCarry64_false_res] <;> rfl
      rw [eq,show get s10 1 = addr (a.state+queue a.preset/4096*4096) from rfl,← BitVec.ofNat_add]
      rw [Nat.add_assoc, show queue a.preset/4096*4096+queue a.preset%4096 = queue a.preset by omega] <;> rfl)
    (Event.mk.injEq .. |>.mpr ⟨H10.pc,H10.sp,rfl,rfl⟩) rfl rfl
  obtain ⟨step11,H12⟩ := readStep ha (s := s11) H11 2 1 8 (header a+8)
    (by decide) (by cases a.preset <;> decide) rfl (by
      have loc : get s11 1 = addr (header a) := by rfl
      rw [loc,← BitVec.ofNat_add] <;> rfl)
    (fun j hj => by left;unfold Within;rw [← BitVec.ofNat_add,BitVec.toNat_ofNat,Nat.mod_eq_of_lt (by omega)];omega)
  have val11 : u64At s11.mem.read8 (header a+8) = a.count := by
    change u64At s9.mem.read8 _ = _
    rw [mem];exact he.countEq
  rw [val11] at step11 H12
  let s12 := (put s11 2 (addr (a.count))).advancePC
  obtain ⟨step12,H13⟩ := readStep ha (s := s12) H12 3 1 0 (header a)
    (by decide) (by cases a.preset <;> decide) rfl (by
      have loc : get s12 1 = addr (header a) := by simp (config := {decide := true}) only [s12, s11, s10, getNext, getPc, getPS, getPutOther, getPutSame] <;> rfl
      rw [loc,← BitVec.ofNat_add] <;> rfl)
    (fun j hj => by left;unfold Within;rw [← BitVec.ofNat_add,BitVec.toNat_ofNat,Nat.mod_eq_of_lt (by omega)];omega)
  have val12 : u64At s12.mem.read8 (header a) = a.start := by
    change u64At s9.mem.read8 _ = _
    rw [mem];exact he.startEq
  rw [val12] at step12 H13
  let s13 := (put s12 3 (addr (a.start))).advancePC
  let s14 := (put s13 5 (addr (40))).advancePC
  obtain ⟨step13,H14⟩ := logicalStep ha (s := s13) H13 5 (addr (40))
    (by decide) (by cases a.preset <;> decide) (movZ 5 40) rfl (by rw [movZStep];rfl)
    (Event.mk.injEq .. |>.mpr ⟨H13.pc,H13.sp,rfl,rfl⟩) rfl rfl
  let s15 := (put s14 3 (addr (offset a))).advancePC
  obtain ⟨step14,H15⟩ := logicalStep ha (s := s14) H14 3 (addr (offset a))
    (by decide) (by cases a.preset <;> decide) (.dataProc3 .W64 .MADD (r 3) (r 2) (r 5) (r 3)) rfl (by
      have count : get s14 2 = addr (a.count) := by simp (config := {decide := true}) only [s14, s13, s12, s11, s10, getNext, getPc, getPS, getPutOther, getPutSame] <;> rfl
      have sum : get s14 3 = addr (a.start) := by simp (config := {decide := true}) only [s14, s13, s12, s11, s10, getNext, getPc, getPS, getPutOther, getPutSame] <;> rfl
      change (put s14 3 (get s14 3 + get s14 2 * get s14 5)).advancePC = _
      rw [count,sum,show get s14 5 = addr 40 from rfl,← BitVec.ofNat_mul,← BitVec.ofNat_add];rfl)
    (Event.mk.injEq .. |>.mpr ⟨H14.pc,H14.sp,rfl,rfl⟩) rfl rfl
  obtain ⟨step15,H16⟩ := readStep ha (s := s15) H15 6 1 16 (header a+16)
    (by decide) (by cases a.preset <;> decide) rfl (by
      have loc : get s15 1 = addr (header a) := by simp (config := {decide := true}) only [s15, s14, s13, s12, s11, s10, getNext, getPc, getPS, getPutOther, getPutSame] <;> rfl
      rw [loc,← BitVec.ofNat_add] <;> rfl)
    (fun j hj => by left;unfold Within;rw [← BitVec.ofNat_add,BitVec.toNat_ofNat,Nat.mod_eq_of_lt (by omega)];omega)
  have val15 : u64At s15.mem.read8 (header a+16) = a.stop := by
    change u64At s9.mem.read8 _ = _
    rw [mem];exact he.stopEq
  rw [val15] at step15 H16
  let s16 := (put s15 6 (addr (a.stop))).advancePC
  let s17 := (put s16 6 (addr (room a))).advancePC
  obtain ⟨step16,H17⟩ := logicalStep ha (s := s16) H16 6 (addr (room a))
    (by decide) (by cases a.preset <;> decide) (regOp .SUB (r 6) (r 6) (r 3)) rfl (by
      have rhs : get s16 3 = addr (offset a) := by simp (config := {decide := true}) only [s16, s15, s14, s13, s12, s11, s10, getNext, getPc, getPS, getPutOther, getPutSame] <;> rfl
      rw [subRegStep,rhs];change (put s16 6 (addr a.stop - addr (offset a))).advancePC = _
      rw [he.roomEq])
    (Event.mk.injEq .. |>.mpr ⟨H16.pc,H16.sp,rfl,rfl⟩) rfl rfl
  let s18 := (s17.setPState (AddWithCarry64 (addr (room a)) (~~~(addr (40))) true).2).advancePC
  have step17 : Fragment e s17 s18 (quiet e 17) :=
    single ha.1 H17.mem.loaded H17.running H17.pc (by cases a.preset <;> decide)
      (.addSubImm .W64 .SUBS .xzr (r 6) 40 false) rfl rfl rfl (by
        rfl) (Event.mk.injEq .. |>.mpr ⟨H17.pc,H17.sp,rfl,rfl⟩)
  have H18 : Ready e a 18 s18 := H17.flags _
  have rm : room a < 2^64 := by unfold room;omega
  have step18 : Fragment e s18 (if room a < 40 then s18.setPC (s18.pc+100) else s18.advancePC) (quiet e 18) :=
    single ha.1 H18.mem.loaded H18.running H18.pc (by cases a.preset <;> decide)
      (.bCond .CC 100) rfl rfl rfl (by
        change (if ConditionHolds .CC (AddWithCarry64 (addr (room a)) (~~~(addr (40))) true).2 then
          s18.setPC (s18.pc+100) else s18.advancePC) = _
        simp only [condCC,decide_eq_true_eq,BitVec.lt_def,BitVec.toNat_ofNat,Nat.mod_eq_of_lt rm,Nat.mod_eq_of_lt (by decide : 40 < 2^64)])
      (Event.mk.injEq .. |>.mpr ⟨H18.pc,H18.sp,rfl,rfl⟩)
  have rest : Runs e m a (if room a < 40 then s18.setPC (s18.pc+100) else s18.advancePC)
      (if room a < 40 then missLog e else addLog e a) := by
    by_cases bad : room a < 40
    · rw [ite_eq_left bad,ite_eq_left bad]
      have no : ¬Good a := fun h => (Nat.not_le_of_lt bad) (h.fits valid positive)
      exact finish43 ha _ (H18.jump 100 (by decide)) (failure he 1 no (by rw [ite_eq_left valid]) mem)
    · rw [ite_eq_right bad,ite_eq_right bad]
      apply append he ha _ H18.follow
      · simp (config := {decide := true}) only [s18, s17, s16, s15, s14, s13, s12, s11, s10, getNext, getPc, getPS, getPutOther, getPutSame, x0] <;> rfl
      · simp (config := {decide := true}) only [s18, s17, s16, s15, s14, s13, s12, s11, s10, getNext, getPc, getPS, getPutOther, getPutSame] <;> rfl
      · simp (config := {decide := true}) only [s18, s17, s16, s15, s14, s13, s12, s11, s10, getNext, getPc, getPS, getPutOther, getPutSame] <;> rfl
      · simp (config := {decide := true}) only [s18, s17, s16, s15, s14, s13, s12, s11, s10, getNext, getPc, getPS, getPutOther, getPutSame] <;> rfl
      · simp (config := {decide := true}) only [s18, s17, s16, s15, s14, s13, s12, s11, s10, getNext, getPc, getPS, getPutOther, getPutSame, x4] <;> rfl
      · exact mem
      · exact ⟨valid,fun _ _ => by omega⟩
      · exact positive
  obtain ⟨f,walk,post⟩ := rest
  exact ⟨f,step9 _ _ (step10 _ _ (step11 _ _ (step12 _ _ (step13 _ _ (step14 _ _ (step15 _ _ (step16 _ _ (step17 _ _ (step18 _ _ (walk)))))))))),post⟩

private theorem select {e : Env} {a : Args} {m : Lantern.Reference.Memory}
    (he : Entry m a) (ha : admitted e m a) (s3 : State) (H3 : Ready e a 3 s3)
    (x0 : get s3 0 = addr (a.state))
    (x2 : get s3 2 = addr (a.pos))
    (mem : s3.mem.read8 = m) (valid : a.pos < limit a.preset) :
    Runs e m a s3 (validLog e a) := by
  have b := he.bounds
  have val := he.valid valid
  let s4 := (put s3 3 (addr (56))).advancePC
  obtain ⟨step3,H4⟩ := logicalStep ha (s := s3) H3 3 (addr (56))
    (by decide) (by cases a.preset <;> decide) (movZ 3 56) rfl (by rw [movZStep];rfl)
    (Event.mk.injEq .. |>.mpr ⟨H3.pc,H3.sp,rfl,rfl⟩) rfl rfl
  let s5 := (put s4 4 (addr (a.state+payments a.preset/4096*4096))).advancePC
  obtain ⟨step4,H5⟩ := logicalStep ha (s := s4) H4 4 (addr (a.state+payments a.preset/4096*4096))
    (by decide) (by cases a.preset <;> decide) (high 4 (payments a.preset)) rfl (by
      have eq : ∀ p, e.prog.evalInst (high 4 (payments p)) s4 =
          (put s4 4 (get s4 0 + addr (payments p/4096*4096))).advancePC := by
        intro p; cases p <;> simp [Program.evalInst,execInstWithSvc,evalAddSub,State.writeReg,
          State.readReg,addWithCarry64_false_res] <;> rfl
      have state : get s4 0 = addr a.state := by simp (config := {decide := true}) only [s4, getNext, getPc, getPS, getPutOther, getPutSame, x0] <;> rfl
      rw [eq,state,← BitVec.ofNat_add])
    (Event.mk.injEq .. |>.mpr ⟨H4.pc,H4.sp,rfl,rfl⟩) rfl rfl
  let s6 := (put s5 4 (addr (base a))).advancePC
  obtain ⟨step5,H6⟩ := logicalStep ha (s := s5) H5 4 (addr (base a))
    (by decide) (by cases a.preset <;> decide) (immOp .ADD 4 4 (BitVec.ofNat 12 (payments a.preset%4096))) rfl (by
      have eq : ∀ p, e.prog.evalInst (immOp .ADD 4 4 (BitVec.ofNat 12 (payments p%4096))) s5 =
          (put s5 4 (get s5 4 + addr (payments p%4096))).advancePC := by
        intro p; cases p <;> simp [Program.evalInst,execInstWithSvc,evalAddSub,State.writeReg,
          State.readReg,addWithCarry64_false_res] <;> rfl
      rw [eq,show get s5 4 = addr (a.state+payments a.preset/4096*4096) from rfl,← BitVec.ofNat_add]
      rw [Nat.add_assoc, show payments a.preset/4096*4096+payments a.preset%4096 = payments a.preset by omega] <;> rfl)
    (Event.mk.injEq .. |>.mpr ⟨H5.pc,H5.sp,rfl,rfl⟩) rfl rfl
  let s7 := (put s6 4 (addr (payment a))).advancePC
  obtain ⟨step6,H7⟩ := logicalStep ha (s := s6) H6 4 (addr (payment a))
    (by decide) (by cases a.preset <;> decide) (.dataProc3 .W64 .MADD (r 4) (r 2) (r 3) (r 4)) rfl (by
      have count : get s6 2 = addr (a.pos) := by simp (config := {decide := true}) only [s6, s5, s4, getNext, getPc, getPS, getPutOther, getPutSame, x2] <;> rfl
      have sum : get s6 4 = addr (base a) := by simp (config := {decide := true}) only [s6, s5, s4, getNext, getPc, getPS, getPutOther, getPutSame] <;> rfl
      change (put s6 4 (get s6 4 + get s6 2 * get s6 3)).advancePC = _
      rw [count,sum,show get s6 3 = addr 56 from rfl,← BitVec.ofNat_mul,← BitVec.ofNat_add];rfl)
    (Event.mk.injEq .. |>.mpr ⟨H6.pc,H6.sp,rfl,rfl⟩) rfl rfl
  obtain ⟨step7,H8⟩ := readStep ha (s := s7) H7 5 4 32 (payment a+32)
    (by decide) (by cases a.preset <;> decide) rfl (by
      have loc : get s7 4 = addr (payment a) := by rfl
      rw [loc,← BitVec.ofNat_add] <;> rfl)
    (fun j hj => by left;unfold Within;rw [← BitVec.ofNat_add,BitVec.toNat_ofNat,Nat.mod_eq_of_lt (by omega)];omega)
  have val7 : u64At s7.mem.read8 (payment a+32) = a.amount := by
    change u64At s3.mem.read8 _ = _
    rw [mem];exact he.amountEq valid
  rw [val7] at step7 H8
  let s8 := (put s7 5 (addr (a.amount))).advancePC
  have step8 : Fragment e s8 (if a.amount = 0 then s8.setPC (s8.pc+96) else s8.advancePC) (quiet e 8) :=
    single ha.1 H8.mem.loaded H8.running H8.pc (by cases a.preset <;> decide) (.cbz .W64 false (r 5) 96) rfl rfl rfl (by
      change (if addr a.amount == addr 0 then s8.setPC (s8.pc+96) else s8.advancePC) = _
      simp only [beq_iff_eq,natEq _ 0 val.2.2.2 (by decide)]) (Event.mk.injEq .. |>.mpr ⟨H8.pc,H8.sp,rfl,rfl⟩)
  have rest : Runs e m a (if a.amount = 0 then s8.setPC (s8.pc+96) else s8.advancePC)
      (if a.amount = 0 then clearLog e a else checkLog e a) := by
    by_cases zero : a.amount = 0
    · rw [ite_eq_left zero,ite_eq_left zero]
      refine clear he ha _ (H8.jump 96 (by decide)) ?_ ⟨valid,fun _ nz => (nz zero).elim⟩ ?_
      · simp (config := {decide := true}) only [s8, s7, s6, s5, s4, getNext, getPc, getPS, getPutOther, getPutSame] <;> rfl
      · change Clearing m a 0 s3.mem.read8;rw [mem];exact noBid zero
    · rw [ite_eq_right zero,ite_eq_right zero]
      apply space he ha _ H8.follow _ _ mem valid zero
      · simp (config := {decide := true}) only [s8, s7, s6, s5, s4, getNext, getPc, getPS, getPutOther, getPutSame, x0] <;> rfl
      · simp (config := {decide := true}) only [s8, s7, s6, s5, s4, getNext, getPc, getPS, getPutOther, getPutSame] <;> rfl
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
  have x1 : get s0 1 = addr a.index := ha.2.argRegs 1 (by simp [argsList])
  obtain ⟨step0,H1⟩ := readStep ha (s := s0) H0 2 1 0 (a.index)
    (by decide) (by cases a.preset <;> decide) rfl (by
      have loc : get s0 1 = addr (a.index) := by exact x1
      rw [loc,← BitVec.ofNat_add] <;> rfl)
    (fun j hj => by rw [← BitVec.ofNat_add];exact .inr (addrIn he.indexFit hj))
  have val0 : u64At s0.mem.read8 (a.index) = a.pos := by
    change u64At s0.mem.read8 _ = _
    rw [mem];exact he.indexEq
  rw [val0] at step0 H1
  let s1 := (put s0 2 (addr (a.pos))).advancePC
  let s2 := (s1.setPState (AddWithCarry64 (addr a.pos) (~~~(addr (limit a.preset))) true).2).advancePC
  have step1 : Fragment e s1 s2 (quiet e 1) :=
    single ha.1 H1.mem.loaded H1.running H1.pc (by cases a.preset <;> decide)
      (.addSubImm .W64 .SUBS .xzr (r 2) (BitVec.ofNat 12 (limit a.preset)) false) rfl rfl rfl (by
        unfold s2
        cases a.preset <;> rfl) (Event.mk.injEq .. |>.mpr ⟨H1.pc,H1.sp,rfl,rfl⟩)
  have H2 : Ready e a 2 s2 := H1.flags _
  have posLim := he.bounds.2.1
  have maxLim := (layout a.preset).2.2.2.2
  have step2 : Fragment e s2 (if limit a.preset ≤ a.pos then s2.setPC (s2.pc+156) else s2.advancePC) (quiet e 2) :=
    single ha.1 H2.mem.loaded H2.running H2.pc (by cases a.preset <;> decide)
      (.bCond .CS 156) rfl rfl rfl (by
        change (if ConditionHolds .CS (AddWithCarry64 (addr (a.pos)) (~~~(addr (limit a.preset))) true).2 then
          s2.setPC (s2.pc+156) else s2.advancePC) = _
        simp only [ConditionHolds,subC,decide_eq_true_eq,BitVec.toNat_ofNat,Nat.mod_eq_of_lt posLim,Nat.mod_eq_of_lt maxLim])
      (Event.mk.injEq .. |>.mpr ⟨H2.pc,H2.sp,rfl,rfl⟩)
  have rest : Runs e m a (if limit a.preset ≤ a.pos then s2.setPC (s2.pc+156) else s2.advancePC)
      (if limit a.preset ≤ a.pos then [quiet e 41,quiet e 42] else validLog e a) := by
    by_cases bad : limit a.preset ≤ a.pos
    · rw [ite_eq_left bad,ite_eq_left bad]
      have no : ¬Good a := fun h => (Nat.not_lt_of_le bad) h.valid
      exact finish41 ha _ (H2.jump 156 (by decide))
        (failure he 70 no (by rw [ite_eq_right (Nat.not_lt_of_le bad)]) mem)
    · rw [ite_eq_right bad,ite_eq_right bad]
      apply select he ha _ H2.follow _ _ mem (by omega)
      · simp (config := {decide := true}) only [s2, s1, getNext, getPc, getPS, getPutOther, getPutSame, x0] <;> rfl
      · simp (config := {decide := true}) only [s2, s1, getNext, getPc, getPS, getPutOther, getPutSame] <;> rfl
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
  have idx (j : Nat) (hj : j < 8) : Readable a (addr a.index + addr j) := by
    rw [← BitVec.ofNat_add]
    exact .inr (addrIn he.indexFit hj)
  have clear (ok : Good a) : Safe e a (clearLog e a) 9 := by
    have := he.valid ok.valid
    have erase (i : Nat) (hi : i < 7) (j : Nat) (hj : j < 8) :
        Writable a (addr (payment a + 8 * i) + addr j) := by
      rw [← BitVec.ofNat_add]
      exact ok.zero hi (addrIn (by unfold Fits;omega) hj)
    exact (((((((((nil.skip 40).skip 39).io 38 true (payment a + 8*6) 8 (erase 6 (by decide))).io 37 true (payment a + 8*5) 8 (erase 5 (by decide))).io 36 true (payment a + 8*4) 8 (erase 4 (by decide))).io 35 true (payment a + 8*3) 8 (erase 3 (by decide))).io 34 true (payment a + 8*2) 8 (erase 2 (by decide))).io 33 true (payment a + 8*1) 8 (erase 1 (by decide))).io 32 true (payment a + 8*0) 8 (erase 0 (by decide)))
  have append (ok : Good a) (nz : a.amount ≠ 0) : Safe e a (addLog e a) 22 := by
    have := he.valid ok.valid
    have := he.space ok nz
    have source (i : Nat) (hi : i < 5) (j : Nat) (hj : j < 8) :
        Readable a (addr (src a + 8 * i) + addr j) := by
      left
      unfold Within src
      rw [← BitVec.ofNat_add,BitVec.toNat_ofNat,Nat.mod_eq_of_lt (by omega)]
      omega
    have data (i : Nat) (hi : i < 5) (j : Nat) (hj : j < 8) :
        Writable a (addr (dst a + 8 * i) + addr j) := by
      rw [← BitVec.ofNat_add]
      exact ok.data nz hi (addrIn (by unfold Fits;omega) hj)
    have cnt (j : Nat) (hj : j < 8) : Writable a (addr (header a+8) + addr j) := by
      rw [← BitVec.ofNat_add]
      exact ok.count nz (addrIn (by unfold Fits;omega) hj)
    exact ((((((((((((((clear ok).io 31 true (dst a + 8*4) 8 (data 4 (by decide))).io 30 false (src a + 8*4) 8 (source 4 (by decide))).io 29 true (dst a + 8*3) 8 (data 3 (by decide))).io 28 false (src a + 8*3) 8 (source 3 (by decide))).io 27 true (dst a + 8*2) 8 (data 2 (by decide))).io 26 false (src a + 8*2) 8 (source 2 (by decide))).io 25 true (dst a + 8*1) 8 (data 1 (by decide))).io 24 false (src a + 8*1) 8 (source 1 (by decide))).io 23 true (dst a + 8*0) 8 (data 0 (by decide))).io 22 false (src a + 8*0) 8 (source 0 (by decide))).skip 21).io 20 true (header a+8) 8 cnt).skip 19)
  have check (v : a.pos < limit a.preset) (nz : a.amount ≠ 0) : Safe e a (checkLog e a) 33 := by
    have field (i : Nat) (hi : i ≤ 16) (j : Nat) (hj : j < 8) :
        Readable a (addr (header a + i) + addr j) := by
      left
      unfold Within
      rw [← BitVec.ofNat_add,BitVec.toNat_ofNat,Nat.mod_eq_of_lt (by omega)]
      omega
    have rest : Safe e a (if room a < 40 then missLog e else addLog e a) 22 := by
      split
      · exact ((nil.skip 44).skip 43).raise (by decide)
      · exact append ⟨v,fun _ _ => by omega⟩ nz
    exact ((((((((((rest.skip 18).skip 17).skip 16).io 15 false (header a+16) 8 (field 16 (by decide))).skip 14).skip 13).io 12 false (header a) 8 (field 0 (by decide))).io 11 false (header a+8) 8 (field 8 (by decide))).skip 10).skip 9).raise (by decide)
  have body (v : a.pos < limit a.preset) : Safe e a (validLog e a) 41 := by
    have := he.valid v
    have amt (j : Nat) (hj : j < 8) : Readable a (addr (payment a+32) + addr j) := by
      left
      unfold Within
      rw [← BitVec.ofNat_add,BitVec.toNat_ofNat,Nat.mod_eq_of_lt (by omega)]
      omega
    have rest : Safe e a (if a.amount = 0 then clearLog e a else checkLog e a) 33 := by
      split
      · exact (clear ⟨v,fun _ _ => by contradiction⟩).raise (by decide)
      · exact check v (by assumption)
    exact ((((((rest.skip 8).io 7 false (payment a+32) 8 amt).skip 6).skip 5).skip 4).skip 3).raise (by decide)
  have rest : Safe e a (if limit a.preset ≤ a.pos then [quiet e 41,quiet e 42] else validLog e a) 41 := by
    split
    · exact ((nil.skip 42).skip 41).raise (by decide)
    · exact body (by omega)
  exact (((rest.skip 2).skip 1).io 0 false (a.index) 8 idx).raise (by unfold stepBound;decide)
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
  simp only [footprint,validLog,checkLog,addLog,clearLog,missLog,readLog,writeLog,quiet,pcAt,hp.1,hp.2.2.2.2.2.1]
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

abbrev ControlTrace := Lantern.Reference.SettleBuilderPayment.ControlTrace machine controlExecution

theorem controlTrace : ControlTrace := by
  intro e₁ e₂ m₁ m₂ a f₁ f₂ pcs₁ pcs₂ he₁ he₂ ha₁ ha₂ hp hm ex₁ ex₂
  obtain ⟨_, hw₁, _⟩ := execution e₁ m₁ a he₁ ha₁
  obtain ⟨_, hw₂, _⟩ := execution e₂ m₂ a he₂ ha₂
  obtain ⟨t₁, hx₁, rfl⟩ := ex₁
  obtain ⟨t₂, hx₂, rfl⟩ := ex₂
  rw [(DWalk.unique hx₁ hw₁).2, (DWalk.unique hx₂ hw₂).2]
  exact congrArg (List.map Event.pc) (sameLog he₁ hp hm)
private def sampleArgs : Args := ⟨0x2000000,0x2010000,.minimal,0x8000,0x4000,0,0x8000,0,0⟩
private def sampleBase : Lantern.Reference.Address := 0x37b040
private def sampleProg : Program := .ofWords sampleBase (words .minimal).toList
private def sampleData (p : Lantern.Reference.Address) : BitVec 8 :=
  if p = 0x2000001 ∨ p = 0x2002d29 then 128 else if p = 0x2002d19 then 64 else 0
private def sampleMem : Arm64.Memory := {
  cells := fun p => if sampleBase.toNat ≤ p.toNat ∧ p.toNat < sampleBase.toNat + 180 then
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
  textBytes := 180
  calleeName := fun _ => ""
  mkEvent := event
  stackBytes := 0
  entryOffset := 0
}

private theorem sampleLoaded : (sampleProg).CodeLoaded (sampleMem) := by
  unfold Program.CodeLoaded
  refine ⟨by decide, by decide, ?_⟩
  intro i hi
  change i < 180 at hi
  have hp : (sampleBase + addr i).toNat = 0x37b040 + i := by
    rw [BitVec.toNat_add, BitVec.toNat_ofNat, show sampleBase.toNat = 0x37b040 from rfl,
      Nat.mod_eq_of_lt (by omega : i < 2 ^ 64), Nat.mod_eq_of_lt (by omega)]
  have hi' : (sampleBase + addr i - sampleBase).toNat = i := by
    rw [show sampleBase + addr i - sampleBase = addr i by bv_omega]
    rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]
  have hc : (sampleMem).cells (sampleBase + addr i) = some (some Perm.rx, (sampleProg).code[i]) := by
    simp only [sampleMem, hp, show sampleBase.toNat = 0x37b040 from rfl, hi']
    rw [ite_eq_left (by omega : 0x37b040 ≤ 0x37b040 + i ∧ 0x37b040 + i < 0x37b040 + 180),
      getElem!_pos (sampleProg).code i hi]
  change (sampleMem).read8 (sampleBase + addr i) = _ ∧ (sampleMem).perm (sampleBase + addr i) = some Perm.rx ∧
    (sampleMem).isLazyFree (sampleBase + addr i) = false
  simp [Arm64.Memory.read8, Arm64.Memory.perm, Arm64.Memory.isLazyFree, hc] <;> exact ⟨rfl, rfl⟩

private theorem samplePerm (q : Lantern.Reference.Address) (hq : 0x37b040 + 180 ≤ q.toNat) :
    (sampleMem).canRead q 1 = true ∧ (sampleMem).canWrite q 1 = true := by
  have hc : (sampleMem).cells q = some (some Perm.rw, sampleData q) := by
    change (if 0x37b040 ≤ q.toNat ∧ q.toNat < 0x37b040 + 180 then _ else _) = _
    rw [ite_eq_right (by omega : ¬(0x37b040 ≤ q.toNat ∧ q.toNat < 0x37b040 + 180))]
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
      have hw := ent.written hq
      change 0x2000000 ≤ q.toNat ∧ q.toNat < 0x2000000 + 0x8000 at hw
      change 0x37b040 ≤ q.toNat ∧ q.toNat < 0x37b040 + 180 at h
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
      have hw := ent.written hq
      change 0x2000000 ≤ q.toNat ∧ q.toNat < 0x2000000 + 0x8000 at hw
      exact (samplePerm) q (by omega)

end Lantern.Proofs.ARM64.lantern_settle_builder_payment

namespace Lantern.ARM64.lantern_settle_builder_payment

abbrev machine := Lantern.Proofs.ARM64.lantern_settle_builder_payment.machine
abbrev stepBound := Lantern.Proofs.ARM64.lantern_settle_builder_payment.stepBound

theorem equal : Lantern.Reference.SettleBuilderPayment.spec.Equal .arm64 stepBound machine :=
  Lantern.Proofs.ARM64.lantern_settle_builder_payment.equal

theorem publicTrace : Lantern.Reference.SettleBuilderPayment.spec.PublicTrace machine :=
  Lantern.Proofs.ARM64.lantern_settle_builder_payment.publicTrace

theorem nonVacuity : ∃ e m a, Lantern.Reference.SettleBuilderPayment.spec.entry m a ∧ machine.admissible e m a :=
  Lantern.Proofs.ARM64.lantern_settle_builder_payment.nonVacuity

theorem controlTrace : Lantern.Proofs.ARM64.lantern_settle_builder_payment.ControlTrace :=
  Lantern.Proofs.ARM64.lantern_settle_builder_payment.controlTrace

end Lantern.ARM64.lantern_settle_builder_payment
