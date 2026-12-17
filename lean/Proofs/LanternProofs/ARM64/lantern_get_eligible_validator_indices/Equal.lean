import LanternProofs.ARM64.lantern_seen_size.TailOps
import LanternProofs.ARM64.lantern_store_size.Execution
import LanternReference.GetMaxPayloadGasLimit
import LanternProofs.GetEligibleValidatorIndices
import LanternModels.ARM64.lantern_get_eligible_validator_indicesImage
import LanternProofs.ARM64.lantern_app_store_slot.Loop

namespace Lantern.Proofs.ARM64.lantern_get_eligible_validator_indices

open Arm64 Lantern.Contract Lantern.Models Lantern.Models.ARM64
open Lantern.Reference Lantern.Reference.GetEligibleValidatorIndices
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
  | .mainnet => lantern_get_eligible_validator_indices.words0
  | .minimal => lantern_get_eligible_validator_indices.words1

def lengthOf (_ : Shape) := 41

private abbrev field (dst base : Nat) (off : BitVec 64) : Instr :=
  .ldr .W64 .X64 false (r dst) (.Offset (r base) off)

private abbrev publish (src : Reg) (base : Nat) (off : BitVec 64) : Instr :=
  .str .X64 src (.Offset (r base) off)
private abbrev high (dst n : Nat) : Instr :=
  .addSubImm .W64 .ADD (r dst) (r 0) (BitVec.ofNat 12 (n/4096)) true


def instruction (p : Shape) : Nat → Instr
  | 0 => high 5 (valRef p)
  | 1 => field 2 5 304
  | 2 => movZ 11 24
  | 3 => .addSubShift .W64 .ADD (r 6) (r 11) (r 2) .LSL 3
  | 4 => field 7 1 0
  | 5 => regOp .SUBS .xzr (r 7) (r 6)
  | 6 => .bCond .CC 132
  | 7 => field 3 0 48
  | 8 => .bitfield .W64 .UBFM (r 3) (r 3) (log2SlotsPerEpoch p) 63
  | 9 => .cbz .W64 false (r 3) 8
  | 10 => immOp .SUB 3 3 1
  | 11 => immOp .ADD 10 3 1
  | 12 => field 4 5 296
  | 13 => regOp .ADD (r 4) (r 0) (r 4)
  | 14 => movZ 8 0
  | 15 => movZ 9 0
  | 16 => regOp .SUBS .xzr (r 8) (r 2)
  | 17 => .bCond .CS 72
  | 18 => field 6 4 104
  | 19 => regOp .SUBS .xzr (r 3) (r 6)
  | 20 => .bCond .CC 16
  | 21 => field 6 4 112
  | 22 => regOp .SUBS .xzr (r 3) (r 6)
  | 23 => .bCond .CC 24
  | 24 => .ldr .W32 .B8 false (r 6) (.Offset (r 4) 88)
  | 25 => .cbz .W64 false (r 6) 28
  | 26 => field 6 4 120
  | 27 => regOp .SUBS .xzr (r 10) (r 6)
  | 28 => .bCond .CS 16
  | 29 => .addSubShift .W64 .ADD (r 7) (r 1) (r 9) .LSL 3
  | 30 => publish (r 8) 7 24
  | 31 => immOp .ADD 9 9 1
  | 32 => immOp .ADD 4 4 128
  | 33 => immOp .ADD 8 8 1
  | 34 => .b (-72)
  | 35 => publish (r 11) 1 8
  | 36 => publish (r 9) 1 16
  | 37 => movZ 0 0
  | 38 => retInst
  | 39 => movZ 0 1
  | 40 => retInst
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

private theorem finish37 {e : Env} {a : Args} {m : Lantern.Reference.Memory}
    (ha : admitted e m a) (b : State) (h : Ready e a 37 b)
    (ok : Post m a 0 b.mem.read8) : Runs e m a b [quiet e 37, quiet e 38] := by
  have pc := h.pc
  have loaded : e.prog.CodeLoaded b.mem := h.mem.loaded
  let d := (put b 0 0).advancePC
  let f := d.setPC (ret e)
  have pd : d.pc = pcAt e 38 := advancePcAt (s := put b 0 0) pc
  have saved (k : Nat) (lo : 18 ≤ k) (up : k ≤ 30) : get d k = get e.state k := by
    have same : get b k = get b k := rfl
    simp only [d,getNext,getPutOther _ _ _ _ (apartReg lo up (by decide : 0 < 18)),same]
    exact h.saved k lo up
  have last : e.prog.evalInst retInst d = f := by
    rw [retStep,saved 30 (by decide) (by decide)]
    rfl
  have fetched := fetch (s := d) (i := ⟨38,by unfold lengthOf;decide⟩) ha.1 loaded pd
  rw [show instruction (shape a) 38 = retInst by rfl] at fetched
  have done := DWalk.last (s := d) (prog := e.prog) (mkEv := e.mkEvent) h.running
    fetched (by rfl) (by rw [last]; exact h.running)
  have obs : e.mkEvent retInst d = quiet e 38 := by
    rw [ha.1.mkEvent]
    exact Event.mk.injEq .. |>.mpr ⟨pd,h.sp,rfl,rfl⟩
  rw [last,obs] at done

  have third : Fragment e b d (quiet e 37) :=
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

private theorem finish39 {e : Env} {a : Args} {m : Lantern.Reference.Memory}
    (ha : admitted e m a) (b : State) (h : Ready e a 39 b)
    (ok : Post m a 1 b.mem.read8) : Runs e m a b [quiet e 39, quiet e 40] := by
  have pc := h.pc
  have loaded : e.prog.CodeLoaded b.mem := h.mem.loaded
  let d := (put b 0 1).advancePC
  let f := d.setPC (ret e)
  have pd : d.pc = pcAt e 40 := advancePcAt (s := put b 0 1) pc
  have saved (k : Nat) (lo : 18 ≤ k) (up : k ≤ 30) : get d k = get e.state k := by
    have same : get b k = get b k := rfl
    simp only [d,getNext,getPutOther _ _ _ _ (apartReg lo up (by decide : 0 < 18)),same]
    exact h.saved k lo up
  have last : e.prog.evalInst retInst d = f := by
    rw [retStep,saved 30 (by decide) (by decide)]
    rfl
  have fetched := fetch (s := d) (i := ⟨40,by unfold lengthOf;decide⟩) ha.1 loaded pd
  rw [show instruction (shape a) 40 = retInst by rfl] at fetched
  have done := DWalk.last (s := d) (prog := e.prog) (mkEv := e.mkEvent) h.running
    fetched (by rfl) (by rw [last]; exact h.running)
  have obs : e.mkEvent retInst d = quiet e 40 := by
    rw [ha.1.mkEvent]
    exact Event.mk.injEq .. |>.mpr ⟨pd,h.sp,rfl,rfl⟩
  rw [last,obs] at done

  have third : Fragment e b d (quiet e 39) :=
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


private theorem readByte (prog : Program) (s : State)
    (hc : s.mem.canRead (s.readReg64 (.gpr 4#5) + 88#64) 1 = true) :
    prog.evalInst (.ldr .W32 .B8 false (.gpr 6#5) (.Offset (.gpr 4#5) 88#64)) s =
      (put s 6 ((s.mem.read8 (get s 4 + 88#64)).zeroExtend 64)).advancePC := by
  dsimp only [Program.evalInst,execInstWithSvc,execLdr,checkAddrSPAligned,
    checkRegSPAligned,AddrMode.baseReg,evalAddrMode,MemWidth.bytes,Arm64.Memory.readSized]
  simp only [BitVec.add_zero,hc,Bool.not_true,Bool.false_eq_true,ite_false]
  have eq (v : BitVec 8) : ((v.zeroExtend 64).truncate 32).zeroExtend 64 = v.zeroExtend 64 := by
    apply BitVec.eq_of_toNat_eq
    change (((v.setWidth 64).setWidth 32).setWidth 64).toNat = (v.setWidth 64).toNat
    simp only [BitVec.toNat_setWidth]
    omega
  change (put s 6 (((s.mem.read8 (get s 4 + 88#64)).zeroExtend 64).truncate 32 |>.zeroExtend 64)).advancePC = _
  rw [eq]


def flagLog (e : Env) (i p : Nat) : Event :=
  ⟨pcAt e i,e.state.sp,[⟨false,addr p,1⟩],none⟩

private theorem scaled (x n : Nat) (hn : n < 2^64) :
    addr x + (addr n <<< 3) = addr (x+8*n) := by
  have h : addr n <<< 3 = addr (n*8) := by
    apply BitVec.eq_of_toNat_eq
    rw [BitVec.toNat_shiftLeft,BitVec.toNat_ofNat,Nat.mod_eq_of_lt hn,Nat.shiftLeft_eq];rfl
  rw [h,← BitVec.ofNat_add,Nat.mul_comm 8]


def advanceLog (e : Env) (tail : List Event) := quiet e 32 :: quiet e 33 :: quiet e 34 :: tail
def putLog (e : Env) (a : Args) (i : Nat) (tail : List Event) :=
  quiet e 29 :: writeLog e 30 (cell a (used a i)) :: quiet e 31 :: advanceLog e tail
def flagTail (e : Env) (a : Args) (i : Nat) (tail : List Event) :=
  flagLog e 24 (cursor a i+88) :: quiet e 25 :: (if slashed a i then
    readLog e 26 (cursor a i+120) :: quiet e 27 :: quiet e 28 :: (if prev a+1 < withdraw a i then putLog e a i tail else advanceLog e tail)
    else advanceLog e tail)
def loopLog (e : Env) (a : Args) (i : Nat) : Nat → List Event
  | 0 => quiet e 16 :: quiet e 17 :: writeLog e 35 (a.out+8) :: writeLog e 36 (a.out+16) :: quiet e 37 :: quiet e 38 :: []
  | n+1 =>
    let tail := loopLog e a (i+1) n
    quiet e 16 :: quiet e 17 :: readLog e 18 (cursor a i+104) :: quiet e 19 :: quiet e 20 ::
    (if prev a < act a i then flagTail e a i tail else
      readLog e 21 (cursor a i+112) :: quiet e 22 :: quiet e 23 :: (if prev a < leaveEpoch a i then putLog e a i tail else flagTail e a i tail))
def initLog (e : Env) (a : Args) := quiet e 11 :: readLog e 12 (headAt a) :: quiet e 13 :: quiet e 14 :: quiet e 15 :: loopLog e a 0 a.count
def footprint (e : Env) (_m : Lantern.Reference.Memory) (a : Args) :=
  quiet e 0 :: readLog e 1 (headAt a+8) :: quiet e 2 :: quiet e 3 :: readLog e 4 (a.out) :: quiet e 5 :: quiet e 6 :: (if a.room < need a then quiet e 39 :: quiet e 40 :: [] else
    readLog e 7 (a.state+48) :: quiet e 8 :: quiet e 9 :: (if current a = 0 then initLog e a else quiet e 10 :: initLog e a))

private structure Loop (a : Args) (i : Nat) (s : State) : Prop where
  dst : get s 1 = addr a.out
  num : get s 2 = addr a.count
  epoch : get s 3 = addr (prev a)
  cur : get s 4 = addr (cursor a i)
  idx : get s 8 = addr i
  len : get s 9 = addr (used a i)
  next : get s 10 = addr (prev a+1)
  fixed : get s 11 = addr 24


private theorem advance {e : Env} {a : Args} {m : Lantern.Reference.Memory}
    (he : Entry m a) (ha : admitted e m a) (cap : need a ≤ a.room)
    {i : Nat} (hi : i < a.count) {tail : List Event}
    (cont : ∀ s, Ready e a 16 s → Loop a (i+1) s → Scanned m a (i+1) s.mem.read8 → Runs e m a s tail)
    (s32 : State) (H32 : Ready e a 32 s32)
    (h : Scanned m a (i+1) s32.mem.read8)
    (dst : get s32 1 = addr a.out) (num : get s32 2 = addr a.count)
    (epoch : get s32 3 = addr (prev a)) (cur : get s32 4 = addr (cursor a i))
    (idx : get s32 8 = addr i) (len : get s32 9 = addr (used a (i+1)))
    (nx : get s32 10 = addr (prev a+1)) (fixed : get s32 11 = addr 24) :
    Runs e m a s32 (advanceLog e tail) := by
  have hb := he.bounds
  have mono : cursor a 0 ≤ cursor a a.count := by unfold cursor;omega
  have hc := he.range hi
  have hu := usedBound a i
  have hn := he.num
  have room : a.out+24+8*a.count ≤ 2^64 := by unfold need at cap;omega
  let s33 := (put s32 4 (addr (cursor a (i+1)))).advancePC
  obtain ⟨step32,H33⟩ := logicalStep ha (s := s32) H32 4 (addr (cursor a (i+1)))
    (by decide) (by unfold lengthOf;decide) (immOp .ADD 4 4 128) rfl (by
      change (put s32 4 (AddWithCarry64 (get s32 4) 128 false).1).advancePC = _
      rw [addWithCarry64_false_res,show get s32 4 = addr (cursor a i) from cur]
      change (put s32 4 (addr (cursor a i) + addr 128)).advancePC = _
      rw [← BitVec.ofNat_add];congr 3)
    (Event.mk.injEq .. |>.mpr ⟨H32.pc,H32.sp,rfl,rfl⟩) rfl rfl
  let s34 := (put s33 8 (addr (i+1))).advancePC
  obtain ⟨step33,H34⟩ := logicalStep ha (s := s33) H33 8 (addr (i+1))
    (by decide) (by unfold lengthOf;decide) (immOp .ADD 8 8 1) rfl (by
      change (put s33 8 (AddWithCarry64 (get s33 8) 1 false).1).advancePC = _
      rw [addWithCarry64_false_res,show get s33 8 = addr (i) from idx]
      change (put s33 8 (addr (i) + addr 1)).advancePC = _
      rw [← BitVec.ofNat_add])
    (Event.mk.injEq .. |>.mpr ⟨H33.pc,H33.sp,rfl,rfl⟩) rfl rfl
  have step34 : Fragment e s34 (s34.setPC (s34.pc+(-72))) (quiet e 34) :=
    single ha.1 H34.mem.loaded H34.running H34.pc (by unfold lengthOf;decide)
      (.b (-72)) rfl rfl rfl (by
        rfl) (Event.mk.injEq .. |>.mpr ⟨H34.pc,H34.sp,rfl,rfl⟩)
  have rest := cont _ (H34.jump (-72) (by decide)) ⟨dst,num,epoch,rfl,rfl,len,nx,fixed⟩ h
  obtain ⟨f,walk,post⟩ := rest
  exact ⟨f,step32 _ _ (step33 _ _ (step34 _ _ (walk))),post⟩

private theorem pushIndex {e : Env} {a : Args} {m : Lantern.Reference.Memory}
    (he : Entry m a) (ha : admitted e m a) (cap : need a ≤ a.room)
    {i : Nat} (hi : i < a.count) {tail : List Event}
    (cont : ∀ s, Ready e a 16 s → Loop a (i+1) s → Scanned m a (i+1) s.mem.read8 → Runs e m a s tail)
    (s29 : State) (H29 : Ready e a 29 s29) (u : Loop a i s29) (h : Scanned m a i s29.mem.read8)
    (yes : selected a i = true) :
    Runs e m a s29 (putLog e a i tail) := by
  have hb := he.bounds
  have mono : cursor a 0 ≤ cursor a a.count := by unfold cursor;omega
  have hc := he.range hi
  have hu := usedBound a i
  have hn := he.num
  have room : a.out+24+8*a.count ≤ 2^64 := by unfold need at cap;omega
  let s30 := (put s29 7 (addr (a.out+8*(used a i)))).advancePC
  obtain ⟨step29,H30⟩ := logicalStep ha (s := s29) H29 7 (addr (a.out+8*(used a i)))
    (by decide) (by unfold lengthOf;decide) (.addSubShift .W64 .ADD (r 7) (r 1) (r 9) .LSL 3) rfl (by
      have effect : e.prog.evalInst (.addSubShift .W64 .ADD (r 7) (r 1) (r 9) .LSL 3) s29 =
          (put s29 7 (get s29 1 + (get s29 9 <<< 3))).advancePC := by
        simp [Program.evalInst,execInstWithSvc,evalAddSub,State.writeReg,State.readReg,addWithCarry64_false_res] <;> rfl
      rw [effect,show get s29 1 = addr (a.out) from u.dst,show get s29 9 = addr (used a i) from u.len,scaled _ _ (by omega)])
    (Event.mk.injEq .. |>.mpr ⟨H29.pc,H29.sp,rfl,rfl⟩) rfl rfl
  obtain ⟨s31,step30,H31,wr,keep⟩ := storeNext ha (s := s30) H30 (r 8) 7 24 (cell a (used a i))
    i (by unfold lengthOf;decide) rfl
    (by change addr (a.out+8*used a i) + addr 24 = _;rw [← BitVec.ofNat_add];unfold cell;congr 1;omega)
    u.idx (by omega) (by unfold Fits cell;omega) (fun _ hq => writableCell cap hi yes hq)
  let s32 := (put s31 9 (addr (used a i+1))).advancePC
  obtain ⟨step31,H32⟩ := logicalStep ha (s := s31) H31 9 (addr (used a i+1))
    (by decide) (by unfold lengthOf;decide) (immOp .ADD 9 9 1) rfl (by
      change (put s31 9 (AddWithCarry64 (get s31 9) 1 false).1).advancePC = _
      rw [addWithCarry64_false_res,show get s31 9 = addr (used a i) from (keep 9).trans u.len]
      change (put s31 9 (addr (used a i) + addr 1)).advancePC = _
      rw [← BitVec.ofNat_add])
    (Event.mk.injEq .. |>.mpr ⟨H31.pc,H31.sp,rfl,rfl⟩) rfl rfl
  have rest := advance he ha cap hi cont _ H32 (h.push he cap hi yes wr)
    ((keep 1).trans u.dst) ((keep 2).trans u.num) ((keep 3).trans u.epoch)
    ((keep 4).trans u.cur) ((keep 8).trans u.idx) (by rw [usedNext yes];rfl)
    ((keep 10).trans u.next) ((keep 11).trans u.fixed)
  obtain ⟨f,walk,post⟩ := rest
  exact ⟨f,step29 _ _ (step30 _ _ (step31 _ _ (walk))),post⟩

private theorem skipIndexStep {e : Env} {a : Args} {m : Lantern.Reference.Memory}
    (he : Entry m a) (ha : admitted e m a) (cap : need a ≤ a.room)
    {i : Nat} (hi : i < a.count) {tail : List Event}
    (cont : ∀ s, Ready e a 16 s → Loop a (i+1) s → Scanned m a (i+1) s.mem.read8 → Runs e m a s tail)
    (s32 : State) (H32 : Ready e a 32 s32) (u : Loop a i s32) (h : Scanned m a i s32.mem.read8)
    (no : selected a i = false) :
    Runs e m a s32 (advanceLog e tail) := by
  have hb := he.bounds
  have mono : cursor a 0 ≤ cursor a a.count := by unfold cursor;omega
  have hc := he.range hi
  have hu := usedBound a i
  have hn := he.num
  have room : a.out+24+8*a.count ≤ 2^64 := by unfold need at cap;omega
  exact advance he ha cap hi cont _ H32 (h.skip no) u.dst u.num u.epoch u.cur u.idx
    (by rw [usedSame no];exact u.len) u.next u.fixed

private theorem withdrawStep {e : Env} {a : Args} {m : Lantern.Reference.Memory}
    (he : Entry m a) (ha : admitted e m a) (cap : need a ≤ a.room)
    {i : Nat} (hi : i < a.count) {tail : List Event}
    (cont : ∀ s, Ready e a 16 s → Loop a (i+1) s → Scanned m a (i+1) s.mem.read8 → Runs e m a s tail)
    (s26 : State) (H26 : Ready e a 26 s26) (u : Loop a i s26) (h : Scanned m a i s26.mem.read8)
    (off : ¬(act a i ≤ prev a ∧ prev a < leaveEpoch a i)) (sl : slashed a i = true) :
    Runs e m a s26 (readLog e 26 (cursor a i+120) :: quiet e 27 :: quiet e 28 :: (if prev a+1 < withdraw a i then putLog e a i tail else advanceLog e tail)) := by
  have hb := he.bounds
  have mono : cursor a 0 ≤ cursor a a.count := by unfold cursor;omega
  have hc := he.range hi
  have hu := usedBound a i
  have hn := he.num
  have room : a.out+24+8*a.count ≤ 2^64 := by unfold need at cap;omega
  obtain ⟨step26,H27⟩ := readStep ha (s := s26) H26 6 4 120 (cursor a i+120)
    (by decide) (by unfold lengthOf;decide) rfl (by rw [u.cur,← BitVec.ofNat_add]) (fun j hj => (by left;rw [← BitVec.ofNat_add];unfold Within;rw [BitVec.toNat_ofNat,Nat.mod_eq_of_lt (by omega)];omega))
  have val26 : u64At s26.mem.read8 (cursor a i+120) = withdraw a i := by
    exact (h.fields he cap hi).2.2.1
  rw [val26] at step26 H27
  let s27 := (put s26 6 (addr (withdraw a i))).advancePC
  have be := EpochBounds a
  let flags27 := (AddWithCarry64 (addr (prev a+1)) (~~~(addr (withdraw a i))) true).2
  let s28 := (s27.setPState flags27).advancePC
  have step27 : Fragment e s27 (s28) (quiet e 27) :=
    single ha.1 H27.mem.loaded H27.running H27.pc (by unfold lengthOf;decide)
      (regOp .SUBS .xzr (r 10) (r 6)) rfl rfl rfl (by
        rw [cmpStep,show get s27 10 = addr (prev a+1) from u.next,show get s27 6 = addr (withdraw a i) from rfl] <;> rfl) (Event.mk.injEq .. |>.mpr ⟨H27.pc,H27.sp,rfl,rfl⟩)
  have H28 := H27.flags flags27
  have step28 : Fragment e s28 (if (prev a+1) < (withdraw a i) then s28.advancePC else s28.setPC (s28.pc+16)) (quiet e 28) :=
    single ha.1 H28.mem.loaded H28.running H28.pc (by unfold lengthOf;decide)
      (.bCond .CS 16) rfl rfl rfl (by
        change (if ConditionHolds .CS flags27 then s28.setPC (s28.pc+16) else s28.advancePC) = _
        unfold flags27
        simp only [ConditionHolds,subC,← Nat.not_lt,ite_not,decide_eq_true_eq,
          BitVec.toNat_ofNat,Nat.mod_eq_of_lt (show (prev a+1) < 2^64 from by omega),
          Nat.mod_eq_of_lt (show (withdraw a i) < 2^64 from UInt64.toNat_lt _)]) (Event.mk.injEq .. |>.mpr ⟨H28.pc,H28.sp,rfl,rfl⟩)
  have rest : Runs e m a (if (prev a+1) < (withdraw a i) then s28.advancePC else s28.setPC (s28.pc+16)) (if prev a+1 < withdraw a i then putLog e a i tail else advanceLog e tail) := by
    by_cases lt : prev a+1 < withdraw a i
    · simp only [ite_eq_left lt]
      exact pushIndex he ha cap hi cont _ H28.follow ⟨u.dst,u.num,u.epoch,u.cur,u.idx,u.len,u.next,u.fixed⟩ h (by simp [selected,sl,lt])
    · simp only [ite_eq_right lt]
      exact skipIndexStep he ha cap hi cont _ (H28.jump 16 (by decide)) ⟨u.dst,u.num,u.epoch,u.cur,u.idx,u.len,u.next,u.fixed⟩ h (by simp [selected,lt];omega)
  obtain ⟨f,walk,post⟩ := rest
  exact ⟨f,step26 _ _ (step27 _ _ (step28 _ _ (walk))),post⟩

private theorem slashedStep {e : Env} {a : Args} {m : Lantern.Reference.Memory}
    (he : Entry m a) (ha : admitted e m a) (cap : need a ≤ a.room)
    {i : Nat} (hi : i < a.count) {tail : List Event}
    (cont : ∀ s, Ready e a 16 s → Loop a (i+1) s → Scanned m a (i+1) s.mem.read8 → Runs e m a s tail)
    (s24 : State) (H24 : Ready e a 24 s24) (u : Loop a i s24) (h : Scanned m a i s24.mem.read8)
    (off : ¬(act a i ≤ prev a ∧ prev a < leaveEpoch a i)) :
    Runs e m a s24 (flagTail e a i tail) := by
  have hb := he.bounds
  have mono : cursor a 0 ≤ cursor a a.count := by unfold cursor;omega
  have hc := he.range hi
  have hu := usedBound a i
  have hn := he.num
  have room : a.out+24+8*a.count ≤ 2^64 := by unfold need at cap;omega
  let byte := s24.mem.read8 (addr (cursor a i+88))
  let s25 := (put s24 6 (byte.zeroExtend 64)).advancePC
  have ptr : get s24 4+88#64 = addr (cursor a i+88) := by
    rw [u.cur];exact (BitVec.ofNat_add ..).symm
  have perm : s24.mem.canRead (get s24 4+88#64) 1 = true := by
    rw [ptr]
    apply canRead_of_perm_mono H24.mem.perm H24.mem.lazyOk
    apply ha.2.readPerm
    left;unfold Within;rw [BitVec.toNat_ofNat,Nat.mod_eq_of_lt (by omega)];omega
  have step24 : Fragment e s24 s25 (flagLog e 24 (cursor a i+88)) := by
    apply single ha.1 H24.mem.loaded H24.running H24.pc (by unfold lengthOf;decide)
      (.ldr .W32 .B8 false (r 6) (.Offset (r 4) 88)) rfl rfl rfl
    · change e.prog.evalInst (.ldr .W32 .B8 false (.gpr 6#5) (.Offset (.gpr 4#5) 88#64)) s24 = _
      rw [readByte _ _ perm,ptr]
    · exact Event.mk.injEq .. |>.mpr ⟨H24.pc,H24.sp,congrArg (fun p => [DataAccess.mk false p 1]) ptr,rfl⟩
  have H25 : Ready e a 25 s25 := by
    refine ⟨advancePcAt (s := put s24 6 _) H24.pc,H24.running,H24.mem,H24.sp,H24.fp,?_⟩
    intro j lo up
    simp only [s25,getNext,getPutOther _ _ _ _ (apartReg lo up (by decide : 6 < 18)),H24.saved j lo up]
  have test : get s25 6 ≠ 0 ↔ slashed a i = true := by
    rw [← (h.fields he cap hi).2.2.2]
    change (byte.setWidth 64 ≠ 0 ↔ byte.toNat ≠ 0)
    rw [Ne,← BitVec.toNat_inj,BitVec.toNat_setWidth,Nat.mod_eq_of_lt (by have := byte.isLt;omega)]
    rfl
  have step25 : Fragment e s25 (if slashed a i then s25.advancePC else s25.setPC (s25.pc+28)) (quiet e 25) :=
    single ha.1 H25.mem.loaded H25.running H25.pc (by unfold lengthOf;decide)
      (.cbz .W64 false (r 6) 28) rfl rfl rfl (by
        change (if get s25 6 == 0 then s25.setPC (s25.pc+28) else s25.advancePC) = _
        simp only [beq_iff_eq,← test,ne_eq,ite_not]) (Event.mk.injEq .. |>.mpr ⟨H25.pc,H25.sp,rfl,rfl⟩)
  have rest : Runs e m a (if slashed a i then s25.advancePC else s25.setPC (s25.pc+28)) (if slashed a i then
      readLog e 26 (cursor a i+120) :: quiet e 27 :: quiet e 28 :: (if prev a+1 < withdraw a i then putLog e a i tail else advanceLog e tail)
      else advanceLog e tail) := by
    by_cases sl : slashed a i = true
    · simp only [ite_eq_left sl]
      exact withdrawStep he ha cap hi cont _ H25.follow ⟨u.dst,u.num,u.epoch,u.cur,u.idx,u.len,u.next,u.fixed⟩ h off sl
    · simp only [ite_eq_right sl]
      exact skipIndexStep he ha cap hi cont _ (H25.jump 28 (by decide)) ⟨u.dst,u.num,u.epoch,u.cur,u.idx,u.len,u.next,u.fixed⟩ h (by simp [selected,sl];omega)
  obtain ⟨f,walk,post⟩ := rest
  exact ⟨f,step24 _ _ (step25 _ _ (walk)),post⟩

private theorem exitStep {e : Env} {a : Args} {m : Lantern.Reference.Memory}
    (he : Entry m a) (ha : admitted e m a) (cap : need a ≤ a.room)
    {i : Nat} (hi : i < a.count) {tail : List Event}
    (cont : ∀ s, Ready e a 16 s → Loop a (i+1) s → Scanned m a (i+1) s.mem.read8 → Runs e m a s tail)
    (s21 : State) (H21 : Ready e a 21 s21) (u : Loop a i s21) (h : Scanned m a i s21.mem.read8)
    (lo : act a i ≤ prev a) :
    Runs e m a s21 (readLog e 21 (cursor a i+112) :: quiet e 22 :: quiet e 23 :: (if prev a < leaveEpoch a i then putLog e a i tail else flagTail e a i tail)) := by
  have hb := he.bounds
  have mono : cursor a 0 ≤ cursor a a.count := by unfold cursor;omega
  have hc := he.range hi
  have hu := usedBound a i
  have hn := he.num
  have room : a.out+24+8*a.count ≤ 2^64 := by unfold need at cap;omega
  obtain ⟨step21,H22⟩ := readStep ha (s := s21) H21 6 4 112 (cursor a i+112)
    (by decide) (by unfold lengthOf;decide) rfl (by rw [u.cur,← BitVec.ofNat_add]) (fun j hj => (by left;rw [← BitVec.ofNat_add];unfold Within;rw [BitVec.toNat_ofNat,Nat.mod_eq_of_lt (by omega)];omega))
  have val21 : u64At s21.mem.read8 (cursor a i+112) = leaveEpoch a i := by
    exact (h.fields he cap hi).2.1
  rw [val21] at step21 H22
  let s22 := (put s21 6 (addr (leaveEpoch a i))).advancePC
  have be := EpochBounds a
  let flags22 := (AddWithCarry64 (addr (prev a)) (~~~(addr (leaveEpoch a i))) true).2
  let s23 := (s22.setPState flags22).advancePC
  have step22 : Fragment e s22 (s23) (quiet e 22) :=
    single ha.1 H22.mem.loaded H22.running H22.pc (by unfold lengthOf;decide)
      (regOp .SUBS .xzr (r 3) (r 6)) rfl rfl rfl (by
        rw [cmpStep,show get s22 3 = addr (prev a) from u.epoch,show get s22 6 = addr (leaveEpoch a i) from rfl] <;> rfl) (Event.mk.injEq .. |>.mpr ⟨H22.pc,H22.sp,rfl,rfl⟩)
  have H23 := H22.flags flags22
  have step23 : Fragment e s23 (if (prev a) < (leaveEpoch a i) then s23.setPC (s23.pc+24) else s23.advancePC) (quiet e 23) :=
    single ha.1 H23.mem.loaded H23.running H23.pc (by unfold lengthOf;decide)
      (.bCond .CC 24) rfl rfl rfl (by
        change (if ConditionHolds .CC flags22 then s23.setPC (s23.pc+24) else s23.advancePC) = _
        unfold flags22
        simp only [condCC,BitVec.lt_def,decide_eq_true_eq,
          BitVec.toNat_ofNat,Nat.mod_eq_of_lt (show (prev a) < 2^64 from by omega),
          Nat.mod_eq_of_lt (show (leaveEpoch a i) < 2^64 from UInt64.toNat_lt _)]) (Event.mk.injEq .. |>.mpr ⟨H23.pc,H23.sp,rfl,rfl⟩)
  have rest : Runs e m a (if (prev a) < (leaveEpoch a i) then s23.setPC (s23.pc+24) else s23.advancePC) (if prev a < leaveEpoch a i then putLog e a i tail else flagTail e a i tail) := by
    by_cases lt : prev a < leaveEpoch a i
    · simp only [ite_eq_left lt]
      exact pushIndex he ha cap hi cont _ (H23.jump 24 (by decide)) ⟨u.dst,u.num,u.epoch,u.cur,u.idx,u.len,u.next,u.fixed⟩ h (by simp [selected,lo,lt])
    · simp only [ite_eq_right lt]
      exact slashedStep he ha cap hi cont _ H23.follow ⟨u.dst,u.num,u.epoch,u.cur,u.idx,u.len,u.next,u.fixed⟩ h (by omega)
  obtain ⟨f,walk,post⟩ := rest
  exact ⟨f,step21 _ _ (step22 _ _ (step23 _ _ (walk))),post⟩

private theorem actStep {e : Env} {a : Args} {m : Lantern.Reference.Memory}
    (he : Entry m a) (ha : admitted e m a) (cap : need a ≤ a.room)
    {i : Nat} (hi : i < a.count) {tail : List Event}
    (cont : ∀ s, Ready e a 16 s → Loop a (i+1) s → Scanned m a (i+1) s.mem.read8 → Runs e m a s tail)
    (s18 : State) (H18 : Ready e a 18 s18) (u : Loop a i s18) (h : Scanned m a i s18.mem.read8)
     :
    Runs e m a s18 (readLog e 18 (cursor a i+104) :: quiet e 19 :: quiet e 20 :: (if prev a < act a i then flagTail e a i tail else readLog e 21 (cursor a i+112) :: quiet e 22 :: quiet e 23 :: (if prev a < leaveEpoch a i then putLog e a i tail else flagTail e a i tail))) := by
  have hb := he.bounds
  have mono : cursor a 0 ≤ cursor a a.count := by unfold cursor;omega
  have hc := he.range hi
  have hu := usedBound a i
  have hn := he.num
  have room : a.out+24+8*a.count ≤ 2^64 := by unfold need at cap;omega
  obtain ⟨step18,H19⟩ := readStep ha (s := s18) H18 6 4 104 (cursor a i+104)
    (by decide) (by unfold lengthOf;decide) rfl (by rw [u.cur,← BitVec.ofNat_add]) (fun j hj => (by left;rw [← BitVec.ofNat_add];unfold Within;rw [BitVec.toNat_ofNat,Nat.mod_eq_of_lt (by omega)];omega))
  have val18 : u64At s18.mem.read8 (cursor a i+104) = act a i := by
    exact (h.fields he cap hi).1
  rw [val18] at step18 H19
  let s19 := (put s18 6 (addr (act a i))).advancePC
  have be := EpochBounds a
  let flags19 := (AddWithCarry64 (addr (prev a)) (~~~(addr (act a i))) true).2
  let s20 := (s19.setPState flags19).advancePC
  have step19 : Fragment e s19 (s20) (quiet e 19) :=
    single ha.1 H19.mem.loaded H19.running H19.pc (by unfold lengthOf;decide)
      (regOp .SUBS .xzr (r 3) (r 6)) rfl rfl rfl (by
        rw [cmpStep,show get s19 3 = addr (prev a) from u.epoch,show get s19 6 = addr (act a i) from rfl] <;> rfl) (Event.mk.injEq .. |>.mpr ⟨H19.pc,H19.sp,rfl,rfl⟩)
  have H20 := H19.flags flags19
  have step20 : Fragment e s20 (if (prev a) < (act a i) then s20.setPC (s20.pc+16) else s20.advancePC) (quiet e 20) :=
    single ha.1 H20.mem.loaded H20.running H20.pc (by unfold lengthOf;decide)
      (.bCond .CC 16) rfl rfl rfl (by
        change (if ConditionHolds .CC flags19 then s20.setPC (s20.pc+16) else s20.advancePC) = _
        unfold flags19
        simp only [condCC,BitVec.lt_def,decide_eq_true_eq,
          BitVec.toNat_ofNat,Nat.mod_eq_of_lt (show (prev a) < 2^64 from by omega),
          Nat.mod_eq_of_lt (show (act a i) < 2^64 from UInt64.toNat_lt _)]) (Event.mk.injEq .. |>.mpr ⟨H20.pc,H20.sp,rfl,rfl⟩)
  have rest : Runs e m a (if (prev a) < (act a i) then s20.setPC (s20.pc+16) else s20.advancePC) (if prev a < act a i then flagTail e a i tail else readLog e 21 (cursor a i+112) :: quiet e 22 :: quiet e 23 :: (if prev a < leaveEpoch a i then putLog e a i tail else flagTail e a i tail)) := by
    by_cases lt : prev a < act a i
    · simp only [ite_eq_left lt]
      exact slashedStep he ha cap hi cont _ (H20.jump 16 (by decide)) ⟨u.dst,u.num,u.epoch,u.cur,u.idx,u.len,u.next,u.fixed⟩ h (by omega)
    · simp only [ite_eq_right lt]
      exact exitStep he ha cap hi cont _ H20.follow ⟨u.dst,u.num,u.epoch,u.cur,u.idx,u.len,u.next,u.fixed⟩ h (by omega)
  obtain ⟨f,walk,post⟩ := rest
  exact ⟨f,step18 _ _ (step19 _ _ (step20 _ _ (walk))),post⟩

private theorem publishList {e : Env} {a : Args} {m : Lantern.Reference.Memory}
    (he : Entry m a) (ha : admitted e m a) (cap : need a ≤ a.room)
    (s35 : State) (H35 : Ready e a 35 s35) (u : Loop a a.count s35)
    (h : Scanned m a a.count s35.mem.read8) :
    Runs e m a s35 (writeLog e 35 (a.out+8) :: writeLog e 36 (a.out+16) :: quiet e 37 :: quiet e 38 :: []) := by
  have hb := he.bounds
  have mono : cursor a 0 ≤ cursor a a.count := by unfold cursor;omega
  have hu := usedBound a a.count
  have hn := he.num
  have room : 24+8*a.count ≤ a.room := cap
  obtain ⟨s36,step35,H36,off,keep⟩ := storeNext ha (s := s35) H35 (r 11) 1 8 (a.out+8)
    24 (by unfold lengthOf;decide) rfl (by rw [u.dst,← BitVec.ofNat_add]) u.fixed (by decide)
    (by unfold Fits;omega) (by intro q h;refine ⟨cap,?_⟩;unfold Within at *;omega)
  obtain ⟨s37,step36,H37,len,_⟩ := storeNext ha (s := s36) H36 (r 9) 1 16 (a.out+16)
    (used a a.count) (by unfold lengthOf;decide) rfl (by rw [keep,u.dst,← BitVec.ofNat_add]) ((keep 9).trans u.len)
    (by omega) (by unfold Fits;omega) (by intro q h;refine ⟨cap,?_⟩;unfold Within at *;omega)
  have rest := finish37 ha _ H37 (h.finish he cap off len)
  obtain ⟨f,walk,post⟩ := rest
  exact ⟨f,step35 _ _ (step36 _ _ (walk)),post⟩

private theorem scanLoop {e : Env} {a : Args} {m : Lantern.Reference.Memory}
    (he : Entry m a) (ha : admitted e m a) (cap : need a ≤ a.room)
    (n i : Nat) (count : i+n = a.count)
    (s16 : State) (H16 : Ready e a 16 s16) (u : Loop a i s16) (h : Scanned m a i s16.mem.read8) :
    Runs e m a s16 (loopLog e a i n) := by
  induction n generalizing i s16 with
  | zero =>
    have hn := he.num
    let flags16 := (AddWithCarry64 (addr (i)) (~~~(addr (a.count))) true).2
    let s17 := (s16.setPState flags16).advancePC
    have step16 : Fragment e s16 (s17) (quiet e 16) :=
      single ha.1 H16.mem.loaded H16.running H16.pc (by unfold lengthOf;decide)
        (regOp .SUBS .xzr (r 8) (r 2)) rfl rfl rfl (by
          rw [cmpStep,show get s16 8 = addr (i) from u.idx,show get s16 2 = addr (a.count) from u.num] <;> rfl) (Event.mk.injEq .. |>.mpr ⟨H16.pc,H16.sp,rfl,rfl⟩)
    have H17 := H16.flags flags16
    have step17 : Fragment e s17 (if (i) < (a.count) then s17.advancePC else s17.setPC (s17.pc+72)) (quiet e 17) :=
      single ha.1 H17.mem.loaded H17.running H17.pc (by unfold lengthOf;decide)
        (.bCond .CS 72) rfl rfl rfl (by
          change (if ConditionHolds .CS flags16 then s17.setPC (s17.pc+72) else s17.advancePC) = _
          unfold flags16
          simp only [ConditionHolds,subC,← Nat.not_lt,ite_not,decide_eq_true_eq,
            BitVec.toNat_ofNat,Nat.mod_eq_of_lt (show (i) < 2^64 from by omega),
            Nat.mod_eq_of_lt (show (a.count) < 2^64 from by omega)]) (Event.mk.injEq .. |>.mpr ⟨H17.pc,H17.sp,rfl,rfl⟩)
    have eq : i = a.count := by omega
    have lt : ¬i < a.count := by omega
    rw [ite_eq_right lt] at step17
    subst i
    have rest := publishList he ha cap _ (H17.jump 72 (by decide)) ⟨u.dst,u.num,u.epoch,u.cur,u.idx,u.len,u.next,u.fixed⟩ h
    obtain ⟨f,walk,post⟩ := rest
    exact ⟨f,step16 _ _ (step17 _ _ walk),post⟩
  | succ n ih =>
    have hn := he.num
    let flags16 := (AddWithCarry64 (addr (i)) (~~~(addr (a.count))) true).2
    let s17 := (s16.setPState flags16).advancePC
    have step16 : Fragment e s16 (s17) (quiet e 16) :=
      single ha.1 H16.mem.loaded H16.running H16.pc (by unfold lengthOf;decide)
        (regOp .SUBS .xzr (r 8) (r 2)) rfl rfl rfl (by
          rw [cmpStep,show get s16 8 = addr (i) from u.idx,show get s16 2 = addr (a.count) from u.num] <;> rfl) (Event.mk.injEq .. |>.mpr ⟨H16.pc,H16.sp,rfl,rfl⟩)
    have H17 := H16.flags flags16
    have step17 : Fragment e s17 (if (i) < (a.count) then s17.advancePC else s17.setPC (s17.pc+72)) (quiet e 17) :=
      single ha.1 H17.mem.loaded H17.running H17.pc (by unfold lengthOf;decide)
        (.bCond .CS 72) rfl rfl rfl (by
          change (if ConditionHolds .CS flags16 then s17.setPC (s17.pc+72) else s17.advancePC) = _
          unfold flags16
          simp only [ConditionHolds,subC,← Nat.not_lt,ite_not,decide_eq_true_eq,
            BitVec.toNat_ofNat,Nat.mod_eq_of_lt (show (i) < 2^64 from by omega),
            Nat.mod_eq_of_lt (show (a.count) < 2^64 from by omega)]) (Event.mk.injEq .. |>.mpr ⟨H17.pc,H17.sp,rfl,rfl⟩)
    have hi : i < a.count := by omega
    rw [ite_eq_left hi] at step17
    have rest := actStep he ha cap hi (ih (i+1) (by omega)) _ H17.follow ⟨u.dst,u.num,u.epoch,u.cur,u.idx,u.len,u.next,u.fixed⟩ h
    obtain ⟨f,walk,post⟩ := rest
    exact ⟨f,step16 _ _ (step17 _ _ walk),post⟩

private theorem prepare {e : Env} {a : Args} {m : Lantern.Reference.Memory}
    (he : Entry m a) (ha : admitted e m a) (cap : need a ≤ a.room)
    (s11 : State) (H11 : Ready e a 11 s11) (mem : s11.mem.read8 = m)
    (x0 : get s11 0 = addr a.state) (x1 : get s11 1 = addr a.out)
    (x2 : get s11 2 = addr a.count) (x3 : get s11 3 = addr (prev a))
    (x5 : get s11 5 = addr (a.state+valRef (shape a)/4096*4096)) (x11 : get s11 11 = addr 24) :
    Runs e m a s11 (initLog e a) := by
  have hb := he.bounds
  have mono : cursor a 0 ≤ cursor a a.count := by unfold cursor;omega
  let s12 := (put s11 10 (addr (prev a+1))).advancePC
  obtain ⟨step11,H12⟩ := logicalStep ha (s := s11) H11 10 (addr (prev a+1))
    (by decide) (by unfold lengthOf;decide) (immOp .ADD 10 3 1) rfl (by
      change (put s11 10 (AddWithCarry64 (get s11 3) 1 false).1).advancePC = _
      rw [addWithCarry64_false_res,show get s11 3 = addr (prev a) from x3]
      change (put s11 10 (addr (prev a) + addr 1)).advancePC = _
      rw [← BitVec.ofNat_add])
    (Event.mk.injEq .. |>.mpr ⟨H11.pc,H11.sp,rfl,rfl⟩) rfl rfl
  obtain ⟨step12,H13⟩ := readStep ha (s := s12) H12 4 5 296 (headAt a)
    (by decide) (by unfold lengthOf;decide) rfl (by
      have ptr : get s12 5 = addr (a.state+valRef (shape a)/4096*4096) := x5
      rw [ptr,← BitVec.ofNat_add]
      unfold headAt;cases (shape a) <;> simp [Nat.add_assoc,valRef]) (fun j hj => (by left;rw [← BitVec.ofNat_add];unfold Within;rw [BitVec.toNat_ofNat,Nat.mod_eq_of_lt (by omega)];omega))
  have val12 : u64At s12.mem.read8 (headAt a) = a.offset := by
    exact (show s12.mem.read8 = m from mem) ▸ he.offsetEq
  rw [val12] at step12 H13
  let s13 := (put s12 4 (addr (a.offset))).advancePC
  let s14 := (put s13 4 (addr (cursor a 0))).advancePC
  obtain ⟨step13,H14⟩ := logicalStep ha (s := s13) H13 4 (addr (cursor a 0))
    (by decide) (by unfold lengthOf;decide) (regOp .ADD (r 4) (r 0) (r 4)) rfl (by
      rw [addRegStep,show get s13 0 = addr a.state from x0,show get s13 4 = addr a.offset from rfl,
        ← BitVec.ofNat_add];rfl)
    (Event.mk.injEq .. |>.mpr ⟨H13.pc,H13.sp,rfl,rfl⟩) rfl rfl
  let s15 := (put s14 8 (0)).advancePC
  obtain ⟨step14,H15⟩ := logicalStep ha (s := s14) H14 8 (0)
    (by decide) (by unfold lengthOf;decide) (movZ 8 0) rfl (movZStep ..)
    (Event.mk.injEq .. |>.mpr ⟨H14.pc,H14.sp,rfl,rfl⟩) rfl rfl
  let s16 := (put s15 9 (0)).advancePC
  obtain ⟨step15,H16⟩ := logicalStep ha (s := s15) H15 9 (0)
    (by decide) (by unfold lengthOf;decide) (movZ 9 0) rfl (movZStep ..)
    (Event.mk.injEq .. |>.mpr ⟨H15.pc,H15.sp,rfl,rfl⟩) rfl rfl
  have rest := scanLoop he ha cap a.count 0 (by omega) _ H16
    ⟨x1,x2,x3,rfl,rfl,rfl,rfl,x11⟩ (by change Scanned m a 0 s11.mem.read8;rw [mem];exact start ..)
  obtain ⟨f,walk,post⟩ := rest
  exact ⟨f,step11 _ _ (step12 _ _ (step13 _ _ (step14 _ _ (step15 _ _ (walk))))),post⟩

private theorem setup {e : Env} {a : Args} {m : Lantern.Reference.Memory}
    (he : Entry m a) (ha : admitted e m a) (cap : need a ≤ a.room)
    (s7 : State) (H7 : Ready e a 7 s7) (mem : s7.mem.read8 = m)
    (x0 : get s7 0 = addr a.state) (x1 : get s7 1 = addr a.out)
    (x2 : get s7 2 = addr a.count) (x5 : get s7 5 = addr (a.state+valRef (shape a)/4096*4096)) (x11 : get s7 11 = addr 24) :
    Runs e m a s7 (readLog e 7 (a.state+48) :: quiet e 8 :: quiet e 9 :: (if current a = 0 then initLog e a else quiet e 10 :: initLog e a)) := by
  have hb := he.bounds
  have mono : cursor a 0 ≤ cursor a a.count := by unfold cursor;omega
  obtain ⟨step7,H8⟩ := readStep ha (s := s7) H7 3 0 48 (a.state+48)
    (by decide) (by unfold lengthOf;decide) rfl (by rw [x0,← BitVec.ofNat_add]) (fun j hj => (by left;rw [← BitVec.ofNat_add];unfold Within;rw [BitVec.toNat_ofNat,Nat.mod_eq_of_lt (by omega)];omega))
  have val7 : u64At s7.mem.read8 (a.state+48) = a.slot.toNat := by
    rw [mem,he.slotEq]
  rw [val7] at step7 H8
  let s8 := (put s7 3 (addr (a.slot.toNat))).advancePC
  let s9 := (put s8 3 (addr (current a))).advancePC
  obtain ⟨step8,H9⟩ := logicalStep ha (s := s8) H8 3 (addr (current a))
    (by decide) (by unfold lengthOf;decide) (.bitfield .W64 .UBFM (r 3) (r 3) (log2SlotsPerEpoch (shape a)) 63) rfl (by
      have shift : ∀ p, e.prog.evalInst (instruction p 8) s8 =
          (put s8 3 (get s8 3 >>> log2SlotsPerEpoch p)).advancePC := by
        intro p;cases p <;> rfl
      change e.prog.evalInst (instruction (shape a) 8) s8 = _
      rw [shift,show get s8 3 = addr a.slot.toNat from rfl]
      have eq : addr a.slot.toNat >>> log2SlotsPerEpoch (shape a) = addr (current a) := by
        apply BitVec.eq_of_toNat_eq
        rw [BitVec.toNat_ushiftRight,BitVec.toNat_ofNat,BitVec.toNat_ofNat,
          Nat.mod_eq_of_lt a.slot.toNat_lt,Nat.mod_eq_of_lt (EpochBounds a).1];rfl
      rw [eq])
    (Event.mk.injEq .. |>.mpr ⟨H8.pc,H8.sp,rfl,rfl⟩) rfl rfl
  have step9 : Fragment e s9 (if current a = 0 then s9.setPC (s9.pc+8) else s9.advancePC) (quiet e 9) :=
    single ha.1 H9.mem.loaded H9.running H9.pc (by unfold lengthOf;decide)
      (.cbz .W64 false (r 3) 8) rfl rfl rfl (by
        change (if addr (current a) == 0 then s9.setPC (s9.pc+8) else s9.advancePC) = _
        have zero : addr (current a) = 0 ↔ current a = 0 := natEq _ 0 (EpochBounds a).1 (by decide)
        simp only [beq_iff_eq,zero]) (Event.mk.injEq .. |>.mpr ⟨H9.pc,H9.sp,rfl,rfl⟩)
  have rest : Runs e m a (if current a = 0 then s9.setPC (s9.pc+8) else s9.advancePC) (if current a = 0 then initLog e a else quiet e 10 :: initLog e a) := by
    by_cases hz : current a = 0
    · simp only [ite_eq_left hz]
      exact prepare he ha cap _ (H9.jump 8 (by decide)) mem x0 x1 x2
        (by change addr (current a) = addr (prev a);unfold prev;rw [hz]) x5 x11
    · simp only [ite_eq_right hz]
      let s10 := s9.advancePC
      have H10 := H9.follow
      let s11 := (put s10 3 (addr (prev a))).advancePC
      obtain ⟨step10,H11⟩ := logicalStep ha (s := s10) H10 3 (addr (prev a))
        (by decide) (by unfold lengthOf;decide) (immOp .SUB 3 3 1) rfl (by
          change (put s10 3 (AddWithCarry64 (addr (current a)) (~~~1) true).1).advancePC = _
          rw [subResult]
          have eq : current a = prev a + 1 := by unfold prev;omega
          unfold addr;rw [eq,BitVec.ofNat_add];simp [BitVec.add_sub_cancel])
        (Event.mk.injEq .. |>.mpr ⟨H10.pc,H10.sp,rfl,rfl⟩) rfl rfl
      have rest := prepare he ha cap _ H11 mem x0 x1 x2 rfl x5 x11
      obtain ⟨f,walk,post⟩ := rest
      exact ⟨f,step10 _ _ (walk),post⟩
  obtain ⟨f,walk,post⟩ := rest
  exact ⟨f,step7 _ _ (step8 _ _ (step9 _ _ (walk))),post⟩
theorem execution (e : Env) (m : Lantern.Reference.Memory) (a : Args)
    (he : Entry m a) (ha : admitted e m a) :
    Runs e m a e.state (footprint e m a) := by
  let s0 := e.state
  have H0 : Ready e a 0 s0 :=
    ⟨by simpa [s0,pcAt,ha.1.offset] using ha.2.pc,ha.2.running,
      ⟨ha.2.loaded,fun _ => rfl,fun _ h => h⟩,rfl,rfl,fun _ _ _ => rfl⟩
  have mem : s0.mem.read8 = m := funext ha.2.memory
  have x0 : get s0 0 = addr a.state := ha.2.argRegs 0 (by simp [argsList])
  have x1 : get s0 1 = addr a.out := ha.2.argRegs 1 (by simp [argsList])
  have hb := he.bounds
  have mono : cursor a 0 ≤ cursor a a.count := by unfold cursor;omega

  let s1 := (put s0 5 (addr (a.state+valRef (shape a)/4096*4096))).advancePC
  obtain ⟨step0,H1⟩ := logicalStep ha (s := s0) H0 5 (addr (a.state+valRef (shape a)/4096*4096))
    (by decide) (by unfold lengthOf;decide) (high 5 (valRef (shape a))) rfl (by
      have eq : ∀ p, e.prog.evalInst (high 5 (valRef p)) s0 =
          (put s0 5 (get s0 0 + addr (valRef p/4096*4096))).advancePC := by
        intro p; cases p <;> simp [Program.evalInst,execInstWithSvc,evalAddSub,State.writeReg,
          State.readReg,addWithCarry64_false_res] <;> rfl
      have state : get s0 0 = addr a.state := x0
      rw [eq,state,← BitVec.ofNat_add])
    (Event.mk.injEq .. |>.mpr ⟨H0.pc,H0.sp,rfl,rfl⟩) rfl rfl
  have x5 : get s1 5 = addr (a.state+valRef (shape a)/4096*4096) := rfl
  obtain ⟨step1,H2⟩ := readStep ha (s := s1) H1 2 5 304 (headAt a+8)
    (by decide) (by unfold lengthOf;decide) rfl (by
      have ptr : get s1 5 = addr (a.state+valRef (shape a)/4096*4096) := x5
      rw [ptr,← BitVec.ofNat_add]
      unfold headAt;cases (shape a) <;> simp [Nat.add_assoc,valRef]) (fun j hj => (by left;rw [← BitVec.ofNat_add];unfold Within;rw [BitVec.toNat_ofNat,Nat.mod_eq_of_lt (by omega)];omega))
  have val1 : u64At s1.mem.read8 (headAt a+8) = a.count := by
    change u64At s0.mem.read8 _ = _;rw [mem,he.countEq]
  rw [val1] at step1 H2
  let s2 := (put s1 2 (addr (a.count))).advancePC
  let s3 := (put s2 11 (addr 24)).advancePC
  obtain ⟨step2,H3⟩ := logicalStep ha (s := s2) H2 11 (addr 24)
    (by decide) (by unfold lengthOf;decide) (movZ 11 24) rfl (movZStep ..)
    (Event.mk.injEq .. |>.mpr ⟨H2.pc,H2.sp,rfl,rfl⟩) rfl rfl
  have hn := he.num
  let s4 := (put s3 6 (addr (24+8*(a.count)))).advancePC
  obtain ⟨step3,H4⟩ := logicalStep ha (s := s3) H3 6 (addr (24+8*(a.count)))
    (by decide) (by unfold lengthOf;decide) (.addSubShift .W64 .ADD (r 6) (r 11) (r 2) .LSL 3) rfl (by
      have effect : e.prog.evalInst (.addSubShift .W64 .ADD (r 6) (r 11) (r 2) .LSL 3) s3 =
          (put s3 6 (get s3 11 + (get s3 2 <<< 3))).advancePC := by
        simp [Program.evalInst,execInstWithSvc,evalAddSub,State.writeReg,State.readReg,addWithCarry64_false_res] <;> rfl
      rw [effect,show get s3 11 = addr (24) from rfl,show get s3 2 = addr (a.count) from rfl,scaled _ _ (by omega)])
    (Event.mk.injEq .. |>.mpr ⟨H3.pc,H3.sp,rfl,rfl⟩) rfl rfl
  obtain ⟨step4,H5⟩ := readStep ha (s := s4) H4 7 1 0 (a.out)
    (by decide) (by unfold lengthOf;decide) rfl (by have out : get s4 1 = addr a.out := x1;rw [out,← BitVec.ofNat_add,Nat.add_zero]) (fun j hj => (by right;rw [← BitVec.ofNat_add];unfold Within;rw [BitVec.toNat_ofNat,Nat.mod_eq_of_lt (by omega)];omega))
  have val4 : u64At s4.mem.read8 (a.out) = a.room := by
    change u64At s0.mem.read8 _ = _;rw [mem,he.sizeEq]
  rw [val4] at step4 H5
  let s5 := (put s4 7 (addr (a.room))).advancePC
  let flags5 := (AddWithCarry64 (addr (a.room)) (~~~(addr (need a))) true).2
  let s6 := (s5.setPState flags5).advancePC
  have step5 : Fragment e s5 (s6) (quiet e 5) :=
    single ha.1 H5.mem.loaded H5.running H5.pc (by unfold lengthOf;decide)
      (regOp .SUBS .xzr (r 7) (r 6)) rfl rfl rfl (by
        rw [cmpStep,show get s5 7 = addr (a.room) from rfl,show get s5 6 = addr (need a) from rfl] <;> rfl) (Event.mk.injEq .. |>.mpr ⟨H5.pc,H5.sp,rfl,rfl⟩)
  have H6 := H5.flags flags5
  have step6 : Fragment e s6 (if (a.room) < (need a) then s6.setPC (s6.pc+132) else s6.advancePC) (quiet e 6) :=
    single ha.1 H6.mem.loaded H6.running H6.pc (by unfold lengthOf;decide)
      (.bCond .CC 132) rfl rfl rfl (by
        change (if ConditionHolds .CC flags5 then s6.setPC (s6.pc+132) else s6.advancePC) = _
        unfold flags5
        simp only [condCC,BitVec.lt_def,decide_eq_true_eq,
          BitVec.toNat_ofNat,Nat.mod_eq_of_lt (show (a.room) < 2^64 from by rw [← he.sizeEq];exact u64At_lt ..),
          Nat.mod_eq_of_lt (show (need a) < 2^64 from by omega)]) (Event.mk.injEq .. |>.mpr ⟨H6.pc,H6.sp,rfl,rfl⟩)
  have rest : Runs e m a (if (a.room) < (need a) then s6.setPC (s6.pc+132) else s6.advancePC) (if a.room < need a then quiet e 39 :: quiet e 40 :: [] else
      readLog e 7 (a.state+48) :: quiet e 8 :: quiet e 9 :: (if current a = 0 then initLog e a else quiet e 10 :: initLog e a)) := by
    by_cases bad : a.room < need a
    · simp only [ite_eq_left bad]
      apply finish39 ha _ (H6.jump 132 (by decide))
      change Post m a 1 s0.mem.read8;rw [mem];exact short m bad
    · simp only [ite_eq_right bad]
      exact setup he ha (by omega) _ H6.follow mem x0 x1 rfl rfl rfl
  obtain ⟨f,walk,post⟩ := rest
  exact ⟨f,step0 _ _ (step1 _ _ (step2 _ _ (step3 _ _ (step4 _ _ (step5 _ _ (step6 _ _ (walk))))))),post⟩

theorem safety (e : Env) (m : Lantern.Reference.Memory) (a : Args) (he : Entry m a) :
    Safe e a (footprint e m a) (stepBound m a) := by
  have nil : Safe e a [] 0 := ⟨by simp,rfl,by simp,by simp⟩
  have hb := he.bounds
  have mono : cursor a 0 ≤ cursor a a.count := by unfold cursor;omega
  have iter (cap : need a ≤ a.room) (n i : Nat) (ct : i+n = a.count) :
      Safe e a (loopLog e a i n) (6+40*n) := by
    have room : a.out+24+8*a.count ≤ 2^64 := by unfold need at cap;omega
    induction n generalizing i with
    | zero => exact ((((((nil.skip 38).skip 37).io 36 true (a.out+16) 8 (fun j hj => (by refine ⟨cap,?_⟩;rw [← BitVec.ofNat_add];unfold Within;rw [BitVec.toNat_ofNat,Nat.mod_eq_of_lt (by omega)];omega))).io 35 true (a.out+8) 8 (fun j hj => (by refine ⟨cap,?_⟩;rw [← BitVec.ofNat_add];unfold Within;rw [BitVec.toNat_ofNat,Nat.mod_eq_of_lt (by omega)];omega))).skip 17).skip 16)
    | succ n ih =>
      have hi : i < a.count := by omega
      have hc := he.range hi
      have hu := usedBound a i
      have tail := ih (i+1) (by omega)
      let l := loopLog e a (i+1) n
      have adv : Safe e a (advanceLog e l) (6+40*n+3) := (((tail.skip 34).skip 33).skip 32)
      have put (yes : selected a i = true) : Safe e a (putLog e a i l) (6+40*n+6) := by
        have cellFit : cell a (used a i)+8 ≤ 2^64 := by unfold cell;omega
        exact (((adv.skip 31).io 30 true (cell a (used a i)) 8 (fun j hj => (by apply writableCell cap hi yes;rw [← BitVec.ofNat_add];unfold Within;rw [BitVec.toNat_ofNat,Nat.mod_eq_of_lt (by omega)];omega))).skip 29)
      have flag : Safe e a (flagTail e a i l) (6+40*n+11) := by
        unfold flagTail
        split
        · next sl =>
          split
          · next lt =>
            have emit := put (by simp [selected,sl,lt])
            exact (((((emit.skip 28).skip 27).io 26 false (cursor a i+120) 8 (fun j hj => (by left;rw [← BitVec.ofNat_add];unfold Within;rw [BitVec.toNat_ofNat,Nat.mod_eq_of_lt (by omega)];omega))).skip 25).io 24 false (cursor a i+88) 1 (fun j hj => (by left;rw [← BitVec.ofNat_add];unfold Within;rw [BitVec.toNat_ofNat,Nat.mod_eq_of_lt (by omega)];omega)))
          · exact (((((adv.skip 28).skip 27).io 26 false (cursor a i+120) 8 (fun j hj => (by left;rw [← BitVec.ofNat_add];unfold Within;rw [BitVec.toNat_ofNat,Nat.mod_eq_of_lt (by omega)];omega))).skip 25).io 24 false (cursor a i+88) 1 (fun j hj => (by left;rw [← BitVec.ofNat_add];unfold Within;rw [BitVec.toNat_ofNat,Nat.mod_eq_of_lt (by omega)];omega))).raise (by omega)
        · exact ((adv.skip 25).io 24 false (cursor a i+88) 1 (fun j hj => (by left;rw [← BitVec.ofNat_add];unfold Within;rw [BitVec.toNat_ofNat,Nat.mod_eq_of_lt (by omega)];omega))).raise (by omega)
      rw [loopLog]
      split
      · exact (((((flag.skip 20).skip 19).io 18 false (cursor a i+104) 8 (fun j hj => (by left;rw [← BitVec.ofNat_add];unfold Within;rw [BitVec.toNat_ofNat,Nat.mod_eq_of_lt (by omega)];omega))).skip 17).skip 16).raise (by omega)
      · next lo =>
        split
        · next lt =>
          have emit := put (by simp [selected,lt,Nat.le_of_not_gt lo])
          exact ((((((((emit.skip 23).skip 22).io 21 false (cursor a i+112) 8 (fun j hj => (by left;rw [← BitVec.ofNat_add];unfold Within;rw [BitVec.toNat_ofNat,Nat.mod_eq_of_lt (by omega)];omega))).skip 20).skip 19).io 18 false (cursor a i+104) 8 (fun j hj => (by left;rw [← BitVec.ofNat_add];unfold Within;rw [BitVec.toNat_ofNat,Nat.mod_eq_of_lt (by omega)];omega))).skip 17).skip 16).raise (by omega)
        · exact ((((((((flag.skip 23).skip 22).io 21 false (cursor a i+112) 8 (fun j hj => (by left;rw [← BitVec.ofNat_add];unfold Within;rw [BitVec.toNat_ofNat,Nat.mod_eq_of_lt (by omega)];omega))).skip 20).skip 19).io 18 false (cursor a i+104) 8 (fun j hj => (by left;rw [← BitVec.ofNat_add];unfold Within;rw [BitVec.toNat_ofNat,Nat.mod_eq_of_lt (by omega)];omega))).skip 17).skip 16).raise (by omega)
  unfold footprint stepBound
  split
  · exact (((((((((nil.skip 40).skip 39).skip 6).skip 5).io 4 false (a.out) 8 (fun j hj => (by right;rw [← BitVec.ofNat_add];unfold Within;rw [BitVec.toNat_ofNat,Nat.mod_eq_of_lt (by omega)];omega))).skip 3).skip 2).io 1 false (headAt a+8) 8 (fun j hj => (by left;rw [← BitVec.ofNat_add];unfold Within;rw [BitVec.toNat_ofNat,Nat.mod_eq_of_lt (by omega)];omega))).skip 0).raise (by omega)
  · next enough =>
    have tail := iter (by omega) a.count 0 (by omega)
    have setup : Safe e a (initLog e a) (6+40*a.count+5) := (((((tail.skip 15).skip 14).skip 13).io 12 false (headAt a) 8 (fun j hj => (by left;rw [← BitVec.ofNat_add];unfold Within;rw [BitVec.toNat_ofNat,Nat.mod_eq_of_lt (by omega)];omega))).skip 11)
    split
    · exact ((((((((((setup.skip 9).skip 8).io 7 false (a.state+48) 8 (fun j hj => (by left;rw [← BitVec.ofNat_add];unfold Within;rw [BitVec.toNat_ofNat,Nat.mod_eq_of_lt (by omega)];omega))).skip 6).skip 5).io 4 false (a.out) 8 (fun j hj => (by right;rw [← BitVec.ofNat_add];unfold Within;rw [BitVec.toNat_ofNat,Nat.mod_eq_of_lt (by omega)];omega))).skip 3).skip 2).io 1 false (headAt a+8) 8 (fun j hj => (by left;rw [← BitVec.ofNat_add];unfold Within;rw [BitVec.toNat_ofNat,Nat.mod_eq_of_lt (by omega)];omega))).skip 0).raise (by omega)
    · exact (((((((((((setup.skip 10).skip 9).skip 8).io 7 false (a.state+48) 8 (fun j hj => (by left;rw [← BitVec.ofNat_add];unfold Within;rw [BitVec.toNat_ofNat,Nat.mod_eq_of_lt (by omega)];omega))).skip 6).skip 5).io 4 false (a.out) 8 (fun j hj => (by right;rw [← BitVec.ofNat_add];unfold Within;rw [BitVec.toNat_ofNat,Nat.mod_eq_of_lt (by omega)];omega))).skip 3).skip 2).io 1 false (headAt a+8) 8 (fun j hj => (by left;rw [← BitVec.ofNat_add];unfold Within;rw [BitVec.toNat_ofNat,Nat.mod_eq_of_lt (by omega)];omega))).skip 0).raise (by omega)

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
    (_he : Entry m₁ a) (hp : SamePublic e₁ e₂)
    (_hm : ∀ p, contract.readable m₁ a p → ¬contract.secret m₁ a p → m₁ p = m₂ p) :
    footprint e₁ m₁ a = footprint e₂ m₂ a := by

  have loop (n i : Nat) : loopLog e₁ a i n = loopLog e₂ a i n := by
    induction n generalizing i with
    | zero => simp only [loopLog,quiet,writeLog,pcAt,hp.1,hp.2.2.2.2.2.1]
    | succ n ih =>
      rw [loopLog,loopLog,ih]
      simp only [flagTail,putLog,advanceLog,quiet,flagLog,readLog,writeLog,pcAt,hp.1,hp.2.2.2.2.2.1]
  simp only [footprint,initLog,loop,quiet,readLog,pcAt,hp.1,hp.2.2.2.2.2.1]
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

abbrev ControlTrace := Lantern.Reference.GetEligibleValidatorIndices.ControlTrace machine controlExecution

theorem controlTrace : ControlTrace := by
  intro e₁ e₂ m₁ m₂ a f₁ f₂ pcs₁ pcs₂ he₁ he₂ ha₁ ha₂ hp hm ex₁ ex₂
  obtain ⟨_, hw₁, _⟩ := execution e₁ m₁ a he₁ ha₁
  obtain ⟨_, hw₂, _⟩ := execution e₂ m₂ a he₂ ha₂
  obtain ⟨t₁, hx₁, rfl⟩ := ex₁
  obtain ⟨t₂, hx₂, rfl⟩ := ex₂
  rw [(DWalk.unique hx₁ hw₁).2, (DWalk.unique hx₂ hw₂).2]
  exact congrArg (List.map Event.pc) (sameLog he₁ hp hm)
private def sampleArgs : Args := ⟨.minimal,.capella,0x2000000,0x2010000,0x8000,24,0x4000,0,#[]⟩
private def sampleBase : Lantern.Reference.Address := 0x37b040
private def sampleProg : Program := .ofWords sampleBase (words .minimal).toList
private def sampleData (p : Lantern.Reference.Address) : BitVec 8 :=
  if p = 0x2000001 then 128 else
  if p = 0x2001129 then 64 else
  if p = 0x2010000 then 24 else
  if p = 0x2010008 then 24 else
  0
private def sampleMem : Arm64.Memory := {
  cells := fun p => if sampleBase.toNat ≤ p.toNat ∧ p.toNat < sampleBase.toNat + 164 then
    some (some Perm.rx, (sampleProg).code[(p - sampleBase).toNat]!)
    else some (some Perm.rw, sampleData p)
}
private def sampleEnv : Env := {
  state := {
    pc := sampleBase
    sp := 0x3000000
    regs := (RegFile.empty.write 0 (addr sampleArgs.state)).write 1 (addr sampleArgs.out)
    mem := (sampleMem)
    status := .Running
  }
  prog := (sampleProg)
  base := sampleBase
  textBytes := 164
  calleeName := fun _ => ""
  mkEvent := event
  stackBytes := 0
  entryOffset := 0
}

private theorem sampleLoaded : (sampleProg).CodeLoaded (sampleMem) := by
  unfold Program.CodeLoaded
  refine ⟨by decide, by decide, ?_⟩
  intro i hi
  change i < 164 at hi
  have hp : (sampleBase + addr i).toNat = 0x37b040 + i := by
    rw [BitVec.toNat_add, BitVec.toNat_ofNat, show sampleBase.toNat = 0x37b040 from rfl,
      Nat.mod_eq_of_lt (by omega : i < 2 ^ 64), Nat.mod_eq_of_lt (by omega)]
  have hi' : (sampleBase + addr i - sampleBase).toNat = i := by
    rw [show sampleBase + addr i - sampleBase = addr i by bv_omega]
    rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]
  have hc : (sampleMem).cells (sampleBase + addr i) = some (some Perm.rx, (sampleProg).code[i]) := by
    simp only [sampleMem, hp, show sampleBase.toNat = 0x37b040 from rfl, hi']
    rw [ite_eq_left (by omega : 0x37b040 ≤ 0x37b040 + i ∧ 0x37b040 + i < 0x37b040 + 164),
      getElem!_pos (sampleProg).code i hi]
  change (sampleMem).read8 (sampleBase + addr i) = _ ∧ (sampleMem).perm (sampleBase + addr i) = some Perm.rx ∧
    (sampleMem).isLazyFree (sampleBase + addr i) = false
  simp [Arm64.Memory.read8, Arm64.Memory.perm, Arm64.Memory.isLazyFree, hc] <;> exact ⟨rfl, rfl⟩

private theorem samplePerm (q : Lantern.Reference.Address) (hq : 0x37b040 + 164 ≤ q.toNat) :
    (sampleMem).canRead q 1 = true ∧ (sampleMem).canWrite q 1 = true := by
  have hc : (sampleMem).cells q = some (some Perm.rw, sampleData q) := by
    change (if 0x37b040 ≤ q.toNat ∧ q.toNat < 0x37b040 + 164 then _ else _) = _
    rw [ite_eq_right (by omega : ¬(0x37b040 ≤ q.toNat ∧ q.toNat < 0x37b040 + 164))]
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
      have hw : Within 0x2010008 16 q := hq.2
      unfold Within at hw
      change 0x37b040 ≤ q.toNat ∧ q.toNat < 0x37b040 + 164 at h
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
      have hw : Within 0x2010008 16 q := hq.2
      unfold Within at hw
      exact (samplePerm) q (by omega)

end Lantern.Proofs.ARM64.lantern_get_eligible_validator_indices

namespace Lantern.ARM64.lantern_get_eligible_validator_indices

abbrev machine := Lantern.Proofs.ARM64.lantern_get_eligible_validator_indices.machine
abbrev stepBound := Lantern.Proofs.ARM64.lantern_get_eligible_validator_indices.stepBound

theorem equal : Lantern.Reference.GetEligibleValidatorIndices.spec.Equal .arm64 stepBound machine :=
  Lantern.Proofs.ARM64.lantern_get_eligible_validator_indices.equal

theorem publicTrace : Lantern.Reference.GetEligibleValidatorIndices.spec.PublicTrace machine :=
  Lantern.Proofs.ARM64.lantern_get_eligible_validator_indices.publicTrace

theorem nonVacuity : ∃ e m a, Lantern.Reference.GetEligibleValidatorIndices.spec.entry m a ∧ machine.admissible e m a :=
  Lantern.Proofs.ARM64.lantern_get_eligible_validator_indices.nonVacuity

theorem controlTrace : Lantern.Proofs.ARM64.lantern_get_eligible_validator_indices.ControlTrace :=
  Lantern.Proofs.ARM64.lantern_get_eligible_validator_indices.controlTrace

end Lantern.ARM64.lantern_get_eligible_validator_indices
