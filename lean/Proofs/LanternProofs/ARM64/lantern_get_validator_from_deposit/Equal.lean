import LanternProofs.ARM64.lantern_seen_size.TailOps
import LanternProofs.ARM64.lantern_store_size.Execution
import LanternReference.GetMaxPayloadGasLimit
import LanternProofs.GetValidatorFromDeposit
import LanternModels.ARM64.lantern_get_validator_from_depositImage
import LanternProofs.ARM64.lantern_app_store_slot.Loop

namespace Lantern.Proofs.ARM64.lantern_get_validator_from_deposit

open Arm64 Lantern.Contract Lantern.Models Lantern.Models.ARM64
open Lantern.Reference Lantern.Reference.GetValidatorFromDeposit
open Lantern.Proofs.ARM64.Contract Lantern.Proofs.ARM64.Helpers Lantern.Proofs.ARM64.Helpers.Mem
open Lantern.Proofs.ARM64.lantern_app_store_slot
  (r get put load movZ regOp retInst event loadStep movZStep immOp subResult cmpStep subC subZ addRegStep subRegStep retStep
    getPutSame getPutOther getNext getPc pcAt advancePcAt pcForward)

set_option linter.unusedSimpArgs false
set_option maxHeartbeats 550000
set_option maxRecDepth 6144

private abbrev contract := spec


abbrev stepBound (_ : Lantern.Reference.Memory) (_ : Args) := 41

def words (p : Bool) := if p then lantern_get_validator_from_deposit.words1 else lantern_get_validator_from_deposit.words0
def finishAt (_ : Bool) := 38
def lengthOf (p : Bool) := finishAt p + 3

private abbrev field (dst base : Nat) (off : BitVec 64) : Instr :=
  .ldr .W64 .X64 false (r dst) (.Offset (r base) off)


private abbrev publish (src : Reg) (base : Nat) (off : BitVec 64) : Instr :=
  .str .X64 src (.Offset (r base) off)
def instruction (p : Bool) : Nat → Instr
  | 0 => field 4 2 0
  | 1 => movZ 5 0xca00
  | 2 => .moveWide .W64 .MOVK (r 5) 0x3b9a 16
  | 3 => .dataProc2 .W64 .UDIV (r 4) (r 4) (r 5)
  | 4 => .ldr .W32 .B8 false (r 6) (.Offset (r 1) 0)
  | 5 => movZ 7 32
  | 6 => movZ 8 (BitVec.ofNat 16 (cap p))
  | 7 => .addSubImm .W64 .SUBS .xzr (r 6) 2 false
  | 8 => .condSelect .W64 .CSEL (r 7) (r 8) (r 7) .EQ
  | 9 => regOp .SUBS .xzr (r 4) (r 7)
  | 10 => .condSelect .W64 .CSEL (r 4) (r 4) (r 7) .CC
  | 11 => .dataProc3 .W64 .MADD (r 4) (r 4) (r 5) .xzr
  | 12 => field 6 0 0
  | 13 => publish (r 6) 3 0
  | 14 => field 6 0 8
  | 15 => publish (r 6) 3 8
  | 16 => field 6 0 16
  | 17 => publish (r 6) 3 16
  | 18 => field 6 0 24
  | 19 => publish (r 6) 3 24
  | 20 => field 6 0 32
  | 21 => publish (r 6) 3 32
  | 22 => field 6 0 40
  | 23 => publish (r 6) 3 40
  | 24 => field 6 1 0
  | 25 => publish (r 6) 3 48
  | 26 => field 6 1 8
  | 27 => publish (r 6) 3 56
  | 28 => field 6 1 16
  | 29 => publish (r 6) 3 64
  | 30 => field 6 1 24
  | 31 => publish (r 6) 3 72
  | 32 => publish (r 4) 3 80
  | 33 => publish .xzr 3 88
  | 34 => .moveWide .W64 .MOVN (r 6) 0 0
  | 35 => publish (r 6) 3 96
  | 36 => publish (r 6) 3 104
  | 37 => publish (r 6) 3 112
  | 38 => publish (r 6) 3 120
  | 39 => movZ 0 0
  | 40 => retInst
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
  Image e (modern a) ∧ Admissible (argsList a) 0 (spec.readable m a) (spec.writable m a) e m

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

private structure Ready (e : Env) (a : Args) (i : Nat) (s : State) : Prop where
  pc : s.pc = pcAt e i
  running : s.status = .Running
  mem : Stable e s.mem
  sp : s.sp = e.state.sp
  fp : floatingState s = floatingState e.state
  right : get s 0 = addr a.key
  out : get s 3 = addr a.out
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
    (dst base off p : Nat) (small : dst < 18 ∧ dst ≠ 0 ∧ dst ≠ 3)
    (hi : i < lengthOf (modern a)) (op : instruction (modern a) i = field dst base (addr off))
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
  · refine ⟨advancePcAt (s := put s dst _) h.pc,h.running,h.mem,h.sp,h.fp,?_,?_,?_⟩
    · simp only [b,getNext,getPutOther _ _ _ _ (show 0#5 ≠ BitVec.ofNat 5 dst by
        intro eq;have h := congrArg BitVec.toNat eq;simp only [BitVec.toNat_ofNat] at h;omega),h.right]
    · simp only [b,getNext,getPutOther _ _ _ _ (show 3#5 ≠ BitVec.ofNat 5 dst by
        intro eq;have h := congrArg BitVec.toNat eq;simp only [BitVec.toNat_ofNat] at h;omega),h.out]
    · intro j lo up
      simp only [b,getNext,getPutOther _ _ _ _ (apartReg lo up (show dst < 18 by omega)),h.saved j lo up]

private theorem logicalStep {e : Env} {m : Lantern.Reference.Memory} {a : Args}
    (ha : admitted e m a) {s : State} {i : Nat} (h : Ready e a i s)
    (dst : Nat) (v : BitVec 64) (small : dst < 18 ∧ dst ≠ 0 ∧ dst ≠ 3)
    (hi : i < lengthOf (modern a)) (op : Instr) (hw : instruction (modern a) i = op)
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
  · refine ⟨advancePcAt (s := put s dst _) h.pc,h.running,h.mem,h.sp,h.fp,?_,?_,?_⟩
    · simp only [b,getNext,getPutOther _ _ _ _ (show 0#5 ≠ BitVec.ofNat 5 dst by
        intro eq;have h := congrArg BitVec.toNat eq;simp only [BitVec.toNat_ofNat] at h;omega),h.right]
    · simp only [b,getNext,getPutOther _ _ _ _ (show 3#5 ≠ BitVec.ofNat 5 dst by
        intro eq;have h := congrArg BitVec.toNat eq;simp only [BitVec.toNat_ofNat] at h;omega),h.out]
    · intro j lo up
      simp only [b,getNext,getPutOther _ _ _ _ (apartReg lo up (show dst < 18 by omega)),h.saved j lo up]



private theorem Ready.jump {e : Env} {a : Args} {i j : Nat} {s : State}
    (h : Ready e a i s) (off : BitVec 64) (hoff : addr (4*i) + off = addr (4*j)) :
    Ready e a j (s.setPC (s.pc + off)) :=
  ⟨pcForward h.pc off hoff,h.running,h.mem,h.sp,h.fp,h.right,h.out,h.saved⟩

private theorem Ready.follow {e : Env} {a : Args} {i : Nat} {s : State}
    (h : Ready e a i s) : Ready e a (i+1) s.advancePC :=
  ⟨advancePcAt h.pc,h.running,h.mem,h.sp,h.fp,h.right,h.out,h.saved⟩

private theorem Ready.flags {e : Env} {a : Args} {i : Nat} {s : State} (h : Ready e a i s)
    (p : PState) : Ready e a (i+1) (s.setPState p).advancePC :=
  ⟨advancePcAt (s := s.setPState p) h.pc,h.running,h.mem,h.sp,h.fp,h.right,h.out,h.saved⟩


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
    (k : Nat) (src : Reg) (base off p n : Nat) (small : k < lengthOf (modern a)) (pc : b.pc = pcAt e k)
    (op : instruction (modern a) k = publish src base (addr off)) (ptr : get b base + addr off = addr p)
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
    {s : State} {k : Nat} (h : Ready e a k s) (src : Reg) (base off p n : Nat) (small : k < lengthOf (modern a))
    (op : instruction (modern a) k = publish src base (addr off))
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
  refine ⟨t,st,⟨advancePcAt (s := s.setMem _) h.pc,h.running,⟨loaded,?_,?_⟩,h.sp,h.fp,h.right,h.out,h.saved⟩,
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

private theorem finish0 {e : Env} {a : Args} {m : Lantern.Reference.Memory}
    (ha : admitted e m a) (b : State) (h : Ready e a (finishAt (modern a)+1) b)
    (ok : Post m a 0 b.mem.read8) : Runs e m a b [quiet e (finishAt (modern a)+1), quiet e (finishAt (modern a)+2)] := by
  have pc := h.pc
  have loaded : e.prog.CodeLoaded b.mem := h.mem.loaded
  let d := (put b 0 0).advancePC
  let f := d.setPC (ret e)
  have pd : d.pc = pcAt e (finishAt (modern a)+2) := advancePcAt (s := put b 0 0) pc
  have saved (k : Nat) (lo : 18 ≤ k) (up : k ≤ 30) : get d k = get e.state k := by
    have same : get b k = get b k := rfl
    simp only [d,getNext,getPutOther _ _ _ _ (apartReg lo up (by decide : 0 < 18)),same]
    exact h.saved k lo up
  have last : e.prog.evalInst retInst d = f := by
    rw [retStep,saved 30 (by decide) (by decide)]
    rfl
  have fetched := fetch (s := d) (i := ⟨(finishAt (modern a)+2),by unfold lengthOf finishAt;omega⟩) ha.1 loaded pd
  rw [show instruction (modern a) (finishAt (modern a)+2) = retInst by cases modern a <;> rfl] at fetched
  have done := DWalk.last (s := d) (prog := e.prog) (mkEv := e.mkEvent) h.running
    fetched (by rfl) (by rw [last]; exact h.running)
  have obs : e.mkEvent retInst d = quiet e (finishAt (modern a)+2) := by
    rw [ha.1.mkEvent]
    exact Event.mk.injEq .. |>.mpr ⟨pd,h.sp,rfl,rfl⟩
  rw [last,obs] at done

  have third : Fragment e b d (quiet e (finishAt (modern a)+1)) :=
    single ha.1 loaded h.running pc (by unfold lengthOf finishAt;omega) (movZ 0 0)
      (by cases modern a <;> rfl) rfl rfl
      (movZStep e.prog b 0 0) (Event.mk.injEq .. |>.mpr ⟨pc,h.sp,rfl,rfl⟩)
  refine ⟨f,third _ _ done,⟨⟨⟨rfl,h.sp,?_,?_⟩,h.fp⟩,h.running,?_,?_⟩,?_⟩
  · intro j lo up
    exact saved j (by omega) (by omega)
  · exact saved 18 (by decide) (by decide)
  · exact h.mem.perm
  · exact h.mem.lazyOk
  · simp only [f,d,getPc,getNext,getPutSame _ 0 _ (by decide)]
    exact ok



def tagLog (e : Env) (i p : Nat) : Event :=
  ⟨pcAt e i,e.state.sp,[⟨false,addr p,1⟩],none⟩

def tailLog (e : Env) (a : Args) :=
  writeLog e 32 (a.out+80) :: writeLog e 33 (a.out+88) :: quiet e 34 :: writeLog e 35 (a.out+96) :: writeLog e 36 (a.out+104) :: writeLog e 37 (a.out+112) :: writeLog e 38 (a.out+120) :: quiet e 39 :: quiet e 40 :: []

def copyLog (e : Env) (a : Args) :=
  readLog e 12 (source a 0) :: writeLog e 13 (a.out+0) :: readLog e 14 (source a 1) :: writeLog e 15 (a.out+8) :: readLog e 16 (source a 2) :: writeLog e 17 (a.out+16) :: readLog e 18 (source a 3) :: writeLog e 19 (a.out+24) :: readLog e 20 (source a 4) :: writeLog e 21 (a.out+32) :: readLog e 22 (source a 5) :: writeLog e 23 (a.out+40) :: readLog e 24 (source a 6) :: writeLog e 25 (a.out+48) :: readLog e 26 (source a 7) :: writeLog e 27 (a.out+56) :: readLog e 28 (source a 8) :: writeLog e 29 (a.out+64) :: readLog e 30 (source a 9) :: writeLog e 31 (a.out+72) :: tailLog e a

def footprint (e : Env) (_ : Lantern.Reference.Memory) (a : Args) :=
  readLog e 0 (a.amount) :: quiet e 1 :: quiet e 2 :: quiet e 3 :: tagLog e 4 (a.credentials) :: quiet e 5 :: quiet e 6 :: quiet e 7 :: quiet e 8 :: quiet e 9 :: quiet e 10 :: quiet e 11 :: copyLog e a

private theorem publishFields {e : Env} {m : Lantern.Reference.Memory} {a : Args}
    (he : Entry m a) (ha : admitted e m a)
    (s32 : State) (H32 : Ready e a 32 s32) (p10 : Prefix m a 10 s32.mem.read8)
    (bal : get s32 4 = addr (balance m a)) : Runs e m a s32 (tailLog e a) := by
  obtain ⟨s33,step32,H33,w32,reg32⟩ := storeNext ha (s := s32) H32 (r 4) 3 80
    (a.out+80) (value m a 10) (by unfold lengthOf finishAt;decide) rfl
    (by rw [H32.out,← BitVec.ofNat_add]) (bal) (value_lt ..)
    ((outInside a (i := 10) (by decide)).fits he) (outInside a (i := 10) (by decide)).wr
  have p11 := p10.next he (by decide) w32
  obtain ⟨s34,step33,H34,w33,reg33⟩ := storeNext ha (s := s33) H33 .xzr 3 88
    (a.out+88) (value m a 11) (by unfold lengthOf finishAt;decide) rfl
    (by rw [H33.out,← BitVec.ofNat_add]) (rfl) (value_lt ..)
    ((outInside a (i := 11) (by decide)).fits he) (outInside a (i := 11) (by decide)).wr
  have p12 := p11.next he (by decide) w33
  let s35 := (put s34 6 (addr (2^64-1))).advancePC
  obtain ⟨step34,H35⟩ := logicalStep ha (s := s34) H34 6 (addr (2^64-1))
    (by decide) (by unfold lengthOf finishAt;decide) (.moveWide .W64 .MOVN (r 6) 0 0) rfl (rfl)
    (Event.mk.injEq .. |>.mpr ⟨H34.pc,H34.sp,rfl,rfl⟩) rfl rfl
  obtain ⟨s36,step35,H36,w35,reg35⟩ := storeNext ha (s := s35) H35 (r 6) 3 96
    (a.out+96) (value m a 12) (by unfold lengthOf finishAt;decide) rfl
    (by rw [H35.out,← BitVec.ofNat_add]) (rfl) (value_lt ..)
    ((outInside a (i := 12) (by decide)).fits he) (outInside a (i := 12) (by decide)).wr
  have p13 := p12.next he (by decide) w35
  obtain ⟨s37,step36,H37,w36,reg36⟩ := storeNext ha (s := s36) H36 (r 6) 3 104
    (a.out+104) (value m a 13) (by unfold lengthOf finishAt;decide) rfl
    (by rw [H36.out,← BitVec.ofNat_add]) (by change get s36 6 = _;rw [reg35];rfl) (value_lt ..)
    ((outInside a (i := 13) (by decide)).fits he) (outInside a (i := 13) (by decide)).wr
  have p14 := p13.next he (by decide) w36
  obtain ⟨s38,step37,H38,w37,reg37⟩ := storeNext ha (s := s37) H37 (r 6) 3 112
    (a.out+112) (value m a 14) (by unfold lengthOf finishAt;decide) rfl
    (by rw [H37.out,← BitVec.ofNat_add]) (by change get s37 6 = _;rw [reg36,reg35];rfl) (value_lt ..)
    ((outInside a (i := 14) (by decide)).fits he) (outInside a (i := 14) (by decide)).wr
  have p15 := p14.next he (by decide) w37
  obtain ⟨s39,step38,H39,w38,reg38⟩ := storeNext ha (s := s38) H38 (r 6) 3 120
    (a.out+120) (value m a 15) (by unfold lengthOf finishAt;decide) rfl
    (by rw [H38.out,← BitVec.ofNat_add]) (by change get s38 6 = _;rw [reg37,reg36,reg35];rfl) (value_lt ..)
    ((outInside a (i := 15) (by decide)).fits he) (outInside a (i := 15) (by decide)).wr
  have p16 := p15.next he (by decide) w38
  have rest := finish0 ha _ H39 p16.finish
  obtain ⟨f,walk,post⟩ := rest
  exact ⟨f,step32 _ _ (step33 _ _ (step34 _ _ (step35 _ _ (step36 _ _ (step37 _ _ (step38 _ _ (walk))))))),post⟩

private theorem copyFields {e : Env} {m : Lantern.Reference.Memory} {a : Args}
    (he : Entry m a) (ha : admitted e m a)
    (s12 : State) (H12 : Ready e a 12 s12) (p0 : Prefix m a 0 s12.mem.read8)
    (bal : get s12 4 = addr (balance m a)) (cred : get s12 1 = addr a.credentials) :
    Runs e m a s12 (copyLog e a) := by
  have src0 := srcInside a (i := 0) (by decide)
  obtain ⟨step12,H13⟩ := readStep ha (s := s12) H12 6 0 0 (source a 0)
    (by decide) (by unfold lengthOf finishAt;decide) rfl (by rw [H12.right,← BitVec.ofNat_add];rfl) (fun _ hj => src0.atByte he hj)
  let s13 := (put s12 6 (addr (u64At s12.mem.read8 (source a 0)))).advancePC
  obtain ⟨s14,step13,H14,w13,reg13⟩ := storeNext ha (s := s13) H13 (r 6) 3 0
    (a.out+0) (value m a 0) (by unfold lengthOf finishAt;decide) rfl
    (by rw [H13.out,← BitVec.ofNat_add]) (by change addr (u64At s12.mem.read8 (source a 0)) = _;rw [p0.input he src0];rfl) (value_lt ..)
    ((outInside a (i := 0) (by decide)).fits he) (outInside a (i := 0) (by decide)).wr
  have p1 := p0.next he (by decide) w13
  have cred14 : get s14 1 = addr a.credentials := by rw [reg13];exact cred
  have bal14 : get s14 4 = addr (balance m a) := by rw [reg13];exact bal
  have src1 := srcInside a (i := 1) (by decide)
  obtain ⟨step14,H15⟩ := readStep ha (s := s14) H14 6 0 8 (source a 1)
    (by decide) (by unfold lengthOf finishAt;decide) rfl (by rw [H14.right,← BitVec.ofNat_add];rfl) (fun _ hj => src1.atByte he hj)
  let s15 := (put s14 6 (addr (u64At s14.mem.read8 (source a 1)))).advancePC
  obtain ⟨s16,step15,H16,w15,reg15⟩ := storeNext ha (s := s15) H15 (r 6) 3 8
    (a.out+8) (value m a 1) (by unfold lengthOf finishAt;decide) rfl
    (by rw [H15.out,← BitVec.ofNat_add]) (by change addr (u64At s14.mem.read8 (source a 1)) = _;rw [p1.input he src1];rfl) (value_lt ..)
    ((outInside a (i := 1) (by decide)).fits he) (outInside a (i := 1) (by decide)).wr
  have p2 := p1.next he (by decide) w15
  have cred16 : get s16 1 = addr a.credentials := by rw [reg15];exact cred14
  have bal16 : get s16 4 = addr (balance m a) := by rw [reg15];exact bal14
  have src2 := srcInside a (i := 2) (by decide)
  obtain ⟨step16,H17⟩ := readStep ha (s := s16) H16 6 0 16 (source a 2)
    (by decide) (by unfold lengthOf finishAt;decide) rfl (by rw [H16.right,← BitVec.ofNat_add];rfl) (fun _ hj => src2.atByte he hj)
  let s17 := (put s16 6 (addr (u64At s16.mem.read8 (source a 2)))).advancePC
  obtain ⟨s18,step17,H18,w17,reg17⟩ := storeNext ha (s := s17) H17 (r 6) 3 16
    (a.out+16) (value m a 2) (by unfold lengthOf finishAt;decide) rfl
    (by rw [H17.out,← BitVec.ofNat_add]) (by change addr (u64At s16.mem.read8 (source a 2)) = _;rw [p2.input he src2];rfl) (value_lt ..)
    ((outInside a (i := 2) (by decide)).fits he) (outInside a (i := 2) (by decide)).wr
  have p3 := p2.next he (by decide) w17
  have cred18 : get s18 1 = addr a.credentials := by rw [reg17];exact cred16
  have bal18 : get s18 4 = addr (balance m a) := by rw [reg17];exact bal16
  have src3 := srcInside a (i := 3) (by decide)
  obtain ⟨step18,H19⟩ := readStep ha (s := s18) H18 6 0 24 (source a 3)
    (by decide) (by unfold lengthOf finishAt;decide) rfl (by rw [H18.right,← BitVec.ofNat_add];rfl) (fun _ hj => src3.atByte he hj)
  let s19 := (put s18 6 (addr (u64At s18.mem.read8 (source a 3)))).advancePC
  obtain ⟨s20,step19,H20,w19,reg19⟩ := storeNext ha (s := s19) H19 (r 6) 3 24
    (a.out+24) (value m a 3) (by unfold lengthOf finishAt;decide) rfl
    (by rw [H19.out,← BitVec.ofNat_add]) (by change addr (u64At s18.mem.read8 (source a 3)) = _;rw [p3.input he src3];rfl) (value_lt ..)
    ((outInside a (i := 3) (by decide)).fits he) (outInside a (i := 3) (by decide)).wr
  have p4 := p3.next he (by decide) w19
  have cred20 : get s20 1 = addr a.credentials := by rw [reg19];exact cred18
  have bal20 : get s20 4 = addr (balance m a) := by rw [reg19];exact bal18
  have src4 := srcInside a (i := 4) (by decide)
  obtain ⟨step20,H21⟩ := readStep ha (s := s20) H20 6 0 32 (source a 4)
    (by decide) (by unfold lengthOf finishAt;decide) rfl (by rw [H20.right,← BitVec.ofNat_add];rfl) (fun _ hj => src4.atByte he hj)
  let s21 := (put s20 6 (addr (u64At s20.mem.read8 (source a 4)))).advancePC
  obtain ⟨s22,step21,H22,w21,reg21⟩ := storeNext ha (s := s21) H21 (r 6) 3 32
    (a.out+32) (value m a 4) (by unfold lengthOf finishAt;decide) rfl
    (by rw [H21.out,← BitVec.ofNat_add]) (by change addr (u64At s20.mem.read8 (source a 4)) = _;rw [p4.input he src4];rfl) (value_lt ..)
    ((outInside a (i := 4) (by decide)).fits he) (outInside a (i := 4) (by decide)).wr
  have p5 := p4.next he (by decide) w21
  have cred22 : get s22 1 = addr a.credentials := by rw [reg21];exact cred20
  have bal22 : get s22 4 = addr (balance m a) := by rw [reg21];exact bal20
  have src5 := srcInside a (i := 5) (by decide)
  obtain ⟨step22,H23⟩ := readStep ha (s := s22) H22 6 0 40 (source a 5)
    (by decide) (by unfold lengthOf finishAt;decide) rfl (by rw [H22.right,← BitVec.ofNat_add];rfl) (fun _ hj => src5.atByte he hj)
  let s23 := (put s22 6 (addr (u64At s22.mem.read8 (source a 5)))).advancePC
  obtain ⟨s24,step23,H24,w23,reg23⟩ := storeNext ha (s := s23) H23 (r 6) 3 40
    (a.out+40) (value m a 5) (by unfold lengthOf finishAt;decide) rfl
    (by rw [H23.out,← BitVec.ofNat_add]) (by change addr (u64At s22.mem.read8 (source a 5)) = _;rw [p5.input he src5];rfl) (value_lt ..)
    ((outInside a (i := 5) (by decide)).fits he) (outInside a (i := 5) (by decide)).wr
  have p6 := p5.next he (by decide) w23
  have cred24 : get s24 1 = addr a.credentials := by rw [reg23];exact cred22
  have bal24 : get s24 4 = addr (balance m a) := by rw [reg23];exact bal22
  have src6 := srcInside a (i := 6) (by decide)
  obtain ⟨step24,H25⟩ := readStep ha (s := s24) H24 6 1 0 (source a 6)
    (by decide) (by unfold lengthOf finishAt;decide) rfl (by rw [cred24,← BitVec.ofNat_add];rfl) (fun _ hj => src6.atByte he hj)
  let s25 := (put s24 6 (addr (u64At s24.mem.read8 (source a 6)))).advancePC
  obtain ⟨s26,step25,H26,w25,reg25⟩ := storeNext ha (s := s25) H25 (r 6) 3 48
    (a.out+48) (value m a 6) (by unfold lengthOf finishAt;decide) rfl
    (by rw [H25.out,← BitVec.ofNat_add]) (by change addr (u64At s24.mem.read8 (source a 6)) = _;rw [p6.input he src6];rfl) (value_lt ..)
    ((outInside a (i := 6) (by decide)).fits he) (outInside a (i := 6) (by decide)).wr
  have p7 := p6.next he (by decide) w25
  have cred26 : get s26 1 = addr a.credentials := by rw [reg25];exact cred24
  have bal26 : get s26 4 = addr (balance m a) := by rw [reg25];exact bal24
  have src7 := srcInside a (i := 7) (by decide)
  obtain ⟨step26,H27⟩ := readStep ha (s := s26) H26 6 1 8 (source a 7)
    (by decide) (by unfold lengthOf finishAt;decide) rfl (by rw [cred26,← BitVec.ofNat_add];rfl) (fun _ hj => src7.atByte he hj)
  let s27 := (put s26 6 (addr (u64At s26.mem.read8 (source a 7)))).advancePC
  obtain ⟨s28,step27,H28,w27,reg27⟩ := storeNext ha (s := s27) H27 (r 6) 3 56
    (a.out+56) (value m a 7) (by unfold lengthOf finishAt;decide) rfl
    (by rw [H27.out,← BitVec.ofNat_add]) (by change addr (u64At s26.mem.read8 (source a 7)) = _;rw [p7.input he src7];rfl) (value_lt ..)
    ((outInside a (i := 7) (by decide)).fits he) (outInside a (i := 7) (by decide)).wr
  have p8 := p7.next he (by decide) w27
  have cred28 : get s28 1 = addr a.credentials := by rw [reg27];exact cred26
  have bal28 : get s28 4 = addr (balance m a) := by rw [reg27];exact bal26
  have src8 := srcInside a (i := 8) (by decide)
  obtain ⟨step28,H29⟩ := readStep ha (s := s28) H28 6 1 16 (source a 8)
    (by decide) (by unfold lengthOf finishAt;decide) rfl (by rw [cred28,← BitVec.ofNat_add];rfl) (fun _ hj => src8.atByte he hj)
  let s29 := (put s28 6 (addr (u64At s28.mem.read8 (source a 8)))).advancePC
  obtain ⟨s30,step29,H30,w29,reg29⟩ := storeNext ha (s := s29) H29 (r 6) 3 64
    (a.out+64) (value m a 8) (by unfold lengthOf finishAt;decide) rfl
    (by rw [H29.out,← BitVec.ofNat_add]) (by change addr (u64At s28.mem.read8 (source a 8)) = _;rw [p8.input he src8];rfl) (value_lt ..)
    ((outInside a (i := 8) (by decide)).fits he) (outInside a (i := 8) (by decide)).wr
  have p9 := p8.next he (by decide) w29
  have cred30 : get s30 1 = addr a.credentials := by rw [reg29];exact cred28
  have bal30 : get s30 4 = addr (balance m a) := by rw [reg29];exact bal28
  have src9 := srcInside a (i := 9) (by decide)
  obtain ⟨step30,H31⟩ := readStep ha (s := s30) H30 6 1 24 (source a 9)
    (by decide) (by unfold lengthOf finishAt;decide) rfl (by rw [cred30,← BitVec.ofNat_add];rfl) (fun _ hj => src9.atByte he hj)
  let s31 := (put s30 6 (addr (u64At s30.mem.read8 (source a 9)))).advancePC
  obtain ⟨s32,step31,H32,w31,reg31⟩ := storeNext ha (s := s31) H31 (r 6) 3 72
    (a.out+72) (value m a 9) (by unfold lengthOf finishAt;decide) rfl
    (by rw [H31.out,← BitVec.ofNat_add]) (by change addr (u64At s30.mem.read8 (source a 9)) = _;rw [p9.input he src9];rfl) (value_lt ..)
    ((outInside a (i := 9) (by decide)).fits he) (outInside a (i := 9) (by decide)).wr
  have p10 := p9.next he (by decide) w31
  have bal32 : get s32 4 = addr (balance m a) := by rw [reg31];exact bal30
  have rest := publishFields he ha _ H32 p10 bal32
  obtain ⟨f,walk,post⟩ := rest
  exact ⟨f,step12 _ _ (step13 _ _ (step14 _ _ (step15 _ _ (step16 _ _ (step17 _ _ (step18 _ _ (step19 _ _ (step20 _ _ (step21 _ _ (step22 _ _ (step23 _ _ (step24 _ _ (step25 _ _ (step26 _ _ (step27 _ _ (step28 _ _ (step29 _ _ (step30 _ _ (step31 _ _ (walk)))))))))))))))))))),post⟩

private theorem readByte (prog : Program) (s : State)
    (hc : s.mem.canRead (s.readReg64 (.gpr 1#5)) 1 = true) :
    prog.evalInst (.ldr .W32 .B8 false (.gpr 6#5) (.Offset (.gpr 1#5) 0#64)) s =
      (put s 6 ((s.mem.read8 (get s 1)).zeroExtend 64)).advancePC := by
  dsimp only [Program.evalInst,execInstWithSvc,execLdr,checkAddrSPAligned,
    checkRegSPAligned,AddrMode.baseReg,evalAddrMode,MemWidth.bytes,Arm64.Memory.readSized]
  simp only [BitVec.add_zero,hc,Bool.not_true,Bool.false_eq_true,ite_false]
  have eq (v : BitVec 8) : ((v.zeroExtend 64).truncate 32).zeroExtend 64 = v.zeroExtend 64 := by
    apply BitVec.eq_of_toNat_eq
    change (((v.setWidth 64).setWidth 32).setWidth 64).toNat = (v.setWidth 64).toNat
    simp only [BitVec.toNat_setWidth]
    omega
  change (put s 6 (((s.mem.read8 (get s 1)).zeroExtend 64).truncate 32 |>.zeroExtend 64)).advancePC = _
  rw [eq]

theorem execution (e : Env) (m : Lantern.Reference.Memory) (a : Args)
    (he : Entry m a) (ha : admitted e m a) :
    Runs e m a e.state (footprint e m a) := by
  let s0 := e.state
  have H0 : Ready e a 0 s0 :=
    ⟨by simpa [s0,pcAt,ha.1.offset] using ha.2.pc,ha.2.running,
      ⟨ha.2.loaded,fun _ => rfl,fun _ h => h⟩,rfl,rfl,
      ha.2.argRegs 0 (by simp [argsList]),ha.2.argRegs 3 (by simp [argsList]),fun _ _ _ => rfl⟩
  have mem : s0.mem.read8 = m := funext ha.2.memory
  have src : get s0 1 = addr a.credentials := ha.2.argRegs 1 (by simp [argsList])
  have amt : get s0 2 = addr a.amount := ha.2.argRegs 2 (by simp [argsList])
  obtain ⟨step0,H1⟩ := readStep ha (s := s0) H0 4 2 0 a.amount
    (by decide) (by unfold lengthOf finishAt;decide) rfl (by rw [amt];exact BitVec.add_zero _)
    (fun _ hj => (amountInside a).atByte he hj)
  rw [mem] at step0 H1
  let s1 := (put s0 4 (addr (amount m a))).advancePC
  let s2 := (put s1 5 (addr 0xca00)).advancePC
  obtain ⟨step1,H2⟩ := logicalStep ha (s := s1) H1 5 (addr 0xca00)
    (by decide) (by unfold lengthOf finishAt;decide) (movZ 5 0xca00) rfl (rfl)
    (Event.mk.injEq .. |>.mpr ⟨H1.pc,H1.sp,rfl,rfl⟩) rfl rfl
  let s3 := (put s2 5 (addr 1000000000)).advancePC
  obtain ⟨step2,H3⟩ := logicalStep ha (s := s2) H2 5 (addr 1000000000)
    (by decide) (by unfold lengthOf finishAt;decide) (.moveWide .W64 .MOVK (r 5) 0x3b9a 16) rfl (by
      have hcur : s2.readReg64 (r 5) = addr 0xca00 := by
        change get (put s1 5 _).advancePC 5 = _
        rw [getNext,getPutSame _ _ _ (by decide)]
      simp only [Program.evalInst,execInstWithSvc,execMoveWide,State.readReg,State.writeReg,hcur]
      rfl)
    (Event.mk.injEq .. |>.mpr ⟨H2.pc,H2.sp,rfl,rfl⟩) rfl rfl
  let s4 := (put s3 4 (addr (units m a))).advancePC
  obtain ⟨step3,H4⟩ := logicalStep ha (s := s3) H3 4 (addr (units m a))
    (by decide) (by unfold lengthOf finishAt;decide) (.dataProc2 .W64 .UDIV (r 4) (r 4) (r 5)) rfl (by
      have h : addr (amount m a) / addr 1000000000 = addr (units m a) := by
        apply BitVec.eq_of_toNat_eq
        have hlt : amount m a < 2^64 := u64At_lt ..
        rw [BitVec.toNat_udiv,BitVec.toNat_ofNat,Nat.mod_eq_of_lt hlt,BitVec.toNat_ofNat,
          Nat.mod_eq_of_lt (by decide : 1000000000 < 2^64),BitVec.toNat_ofNat,
          Nat.mod_eq_of_lt (by unfold units;omega)]
        rfl
      rw [← h];rfl)
    (Event.mk.injEq .. |>.mpr ⟨H3.pc,H3.sp,rfl,rfl⟩) rfl rfl
  let s5 := (put s4 6 ((tag m a).zeroExtend 64)).advancePC
  have perm : s4.mem.canRead (get s4 1) 1 = true := by
    change e.state.mem.canRead (get s0 1) 1 = true
    rw [src]
    exact ha.2.readPerm _ (by change Readable a (addr a.credentials);simpa only [show addr 0 = 0#64 from rfl,BitVec.add_zero] using (tagInside a).atByte he (i := 0) (by decide))
  have step4 : Fragment e s4 s5 (tagLog e 4 a.credentials) := by
    apply single ha.1 H4.mem.loaded H4.running H4.pc (by unfold lengthOf finishAt;decide)
      (.ldr .W32 .B8 false (r 6) (.Offset (r 1) 0)) rfl rfl rfl
    · have read : s4.mem.read8 (get s4 1) = tag m a := by
        change s0.mem.read8 (get s0 1) = _
        rw [mem,src];rfl
      change e.prog.evalInst (.ldr .W32 .B8 false (.gpr 6#5) (.Offset (.gpr 1#5) 0#64)) s4 = _
      rw [readByte _ _ perm,read]
    · exact Event.mk.injEq .. |>.mpr ⟨H4.pc,H4.sp,congrArg (fun p => [DataAccess.mk false p 1])
        (show get s0 1 + 0#64 = addr a.credentials by rw [src,BitVec.add_zero]),rfl⟩
  have H5 : Ready e a 5 s5 := by
    refine ⟨advancePcAt (s := put s4 6 _) H4.pc,H4.running,H4.mem,H4.sp,H4.fp,H4.right,H4.out,?_⟩
    intro j lo up
    simp only [s5,getNext,getPutOther _ _ _ _ (apartReg lo up (by decide : 6 < 18)),H4.saved j lo up] <;> exact H4.saved j lo up
  let s6 := (put s5 7 (addr 32)).advancePC
  obtain ⟨step5,H6⟩ := logicalStep ha (s := s5) H5 7 (addr 32)
    (by decide) (by unfold lengthOf finishAt;decide) (movZ 7 32) rfl (rfl)
    (Event.mk.injEq .. |>.mpr ⟨H5.pc,H5.sp,rfl,rfl⟩) rfl rfl
  let s7 := (put s6 8 (addr (cap (modern a)))).advancePC
  obtain ⟨step6,H7⟩ := logicalStep ha (s := s6) H6 8 (addr (cap (modern a)))
    (by decide) (by unfold lengthOf finishAt;decide) (movZ 8 (BitVec.ofNat 16 (cap (modern a)))) rfl (by cases modern a <;> rfl)
    (Event.mk.injEq .. |>.mpr ⟨H6.pc,H6.sp,rfl,rfl⟩) rfl rfl
  let flags := (AddWithCarry64 ((tag m a).zeroExtend 64) (~~~(2#64)) true).2
  let s8 := (s7.setPState flags).advancePC
  have H8 : Ready e a 8 s8 := H7.flags flags
  have step7 : Fragment e s7 s8 (quiet e 7) :=
    single ha.1 H7.mem.loaded H7.running H7.pc (by unfold lengthOf finishAt;decide)
      (.addSubImm .W64 .SUBS .xzr (r 6) 2 false) rfl rfl rfl rfl
      (Event.mk.injEq .. |>.mpr ⟨H7.pc,H7.sp,rfl,rfl⟩)
  let s9 := (put s8 7 (addr (limit m a))).advancePC
  obtain ⟨step8,H9⟩ := logicalStep ha (s := s8) H8 7 (addr (limit m a))
    (by decide) (by unfold lengthOf finishAt;decide) (.condSelect .W64 .CSEL (r 7) (r 8) (r 7) .EQ) rfl (by
      have cond : ConditionHolds .EQ flags = decide (tag m a = 2) := by
        unfold flags
        rw [condEQ]
        apply Bool.eq_iff_iff.mpr
        simp only [decide_eq_true_eq]
        bv_omega
      change (put s8 7 (if ConditionHolds .EQ flags then addr (cap (modern a)) else addr 32)).advancePC = _
      simp only [cond,decide_eq_true_eq]
      unfold limit;split <;> rfl)
    (Event.mk.injEq .. |>.mpr ⟨H8.pc,H8.sp,rfl,rfl⟩) rfl rfl
  let flags' := (AddWithCarry64 (addr (units m a)) (~~~addr (limit m a)) true).2
  let s10 := (s9.setPState flags').advancePC
  have H10 : Ready e a 10 s10 := H9.flags flags'
  have step9 : Fragment e s9 s10 (quiet e 9) :=
    single ha.1 H9.mem.loaded H9.running H9.pc (by unfold lengthOf finishAt;decide)
      (regOp .SUBS .xzr (r 4) (r 7)) rfl rfl rfl (cmpStep e.prog s9 4 7)
      (Event.mk.injEq .. |>.mpr ⟨H9.pc,H9.sp,rfl,rfl⟩)
  let s11 := (put s10 4 (addr (min (units m a) (limit m a)))).advancePC
  obtain ⟨step10,H11⟩ := logicalStep ha (s := s10) H10 4 (addr (min (units m a) (limit m a)))
    (by decide) (by unfold lengthOf finishAt;decide) (.condSelect .W64 .CSEL (r 4) (r 4) (r 7) .CC) rfl (by
      have u : units m a < 2^64 := by have h : amount m a < 2^64 := u64At_lt ..;unfold units;omega
      have v : limit m a < 2^64 := by unfold limit cap;repeat' first | split | decide
      change (put s10 4 (if ConditionHolds .CC flags' then addr (units m a) else addr (limit m a))).advancePC = _
      unfold flags'
      simp only [condCC,decide_eq_true_eq,BitVec.lt_def,BitVec.toNat_ofNat,Nat.mod_eq_of_lt u,
        BitVec.toNat_ofNat,Nat.mod_eq_of_lt v]
      split
      · next h => rw [Nat.min_eq_left (Nat.le_of_lt h)]
      · next h => rw [Nat.min_eq_right (Nat.le_of_not_gt h)])
    (Event.mk.injEq .. |>.mpr ⟨H10.pc,H10.sp,rfl,rfl⟩) rfl rfl
  let s12 := (put s11 4 (addr (balance m a))).advancePC
  obtain ⟨step11,H12⟩ := logicalStep ha (s := s11) H11 4 (addr (balance m a))
    (by decide) (by unfold lengthOf finishAt;decide) (.dataProc3 .W64 .MADD (r 4) (r 4) (r 5) .xzr) rfl (by
      change (put s11 4 (0#64 + addr (min (units m a) (limit m a)) * addr 1000000000)).advancePC = _
      rw [BitVec.zero_add,← BitVec.ofNat_mul];rfl)
    (Event.mk.injEq .. |>.mpr ⟨H11.pc,H11.sp,rfl,rfl⟩) rfl rfl
  have p0 : Prefix m a 0 s12.mem.read8 := by
    change Prefix m a 0 s0.mem.read8
    rw [mem];exact start m a
  have rest := copyFields he ha s12 H12 p0 rfl src
  obtain ⟨f,walk,post⟩ := rest
  exact ⟨f,step0 _ _ (step1 _ _ (step2 _ _ (step3 _ _ (step4 _ _ (step5 _ _ (step6 _ _ (step7 _ _ (step8 _ _ (step9 _ _ (step10 _ _ (step11 _ _ (walk)))))))))))),post⟩
structure Safe (e : Env) (a : Args) (l : List Event) (fuel : Nat) : Prop where
  sp : ∀ ev ∈ l, ev.low = e.state.sp
  silent : calls e l = []
  accesses : ∀ x ∈ l.flatMap Event.accesses,
    (∃ p, Mutable a p 8 ∧ x = ⟨true,addr p,8⟩) ∨
      (∃ p n, Inside a p n ∧ x = ⟨false,addr p,n⟩)
  steps : l.length ≤ fuel

private theorem Safe.add {e : Env} {a : Args} {l : List Event} {fuel : Nat}
    (h : Safe e a l fuel) (i : Nat) (xs : List DataAccess)
    (ok : ∀ x ∈ xs, (∃ p, Mutable a p 8 ∧ x = ⟨true,addr p,8⟩) ∨
      (∃ p n, Inside a p n ∧ x = ⟨false,addr p,n⟩)) :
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


private theorem Safe.out {e : Env} {a : Args} {l : List Event} {fuel : Nat}
    (h : Safe e a l fuel) (i : Nat) {p : Nat} (ok : Mutable a p 8) :
    Safe e a (writeLog e i p :: l) (fuel+1) :=
  h.add i _ (fun _ hx => Or.inl ⟨p,ok,List.mem_singleton.mp hx⟩)


private theorem Safe.read {e : Env} {a : Args} {l : List Event} {fuel : Nat}
    (h : Safe e a l fuel) (i : Nat) {p : Nat} (ok : Inside a p 8) :
    Safe e a (readLog e i p :: l) (fuel+1) :=
  h.add i _ (fun _ hx => Or.inr ⟨p,8,ok,List.mem_singleton.mp hx⟩)

private theorem Safe.tagRead {e : Env} {a : Args} {l : List Event} {fuel : Nat}
    (h : Safe e a l fuel) (i : Nat) (p : Nat) (ok : Inside a p 8) :
    Safe e a (tagLog e i p :: l) (fuel+1) :=
  h.add i _ (fun _ hx => Or.inr ⟨p,1,by unfold Inside at *;omega,List.mem_singleton.mp hx⟩)

theorem safety (e : Env) (m : Lantern.Reference.Memory) (a : Args) (_he : Entry m a) :
    Safe e a (footprint e m a) (stepBound m a) := by
  have t41 : Safe e a [] 0 := ⟨by simp,rfl,by simp,by simp⟩
  have t40 := t41.skip 40
  have t39 := t40.skip 39
  have t38 := t39.out 38 (outInside a (i := 15) (by decide))
  have t37 := t38.out 37 (outInside a (i := 14) (by decide))
  have t36 := t37.out 36 (outInside a (i := 13) (by decide))
  have t35 := t36.out 35 (outInside a (i := 12) (by decide))
  have t34 := t35.skip 34
  have t33 := t34.out 33 (outInside a (i := 11) (by decide))
  have t32 := t33.out 32 (outInside a (i := 10) (by decide))
  have t31 := t32.out 31 (outInside a (i := 9) (by decide))
  have t30 := t31.read 30 (srcInside a (i := 9) (by decide))
  have t29 := t30.out 29 (outInside a (i := 8) (by decide))
  have t28 := t29.read 28 (srcInside a (i := 8) (by decide))
  have t27 := t28.out 27 (outInside a (i := 7) (by decide))
  have t26 := t27.read 26 (srcInside a (i := 7) (by decide))
  have t25 := t26.out 25 (outInside a (i := 6) (by decide))
  have t24 := t25.read 24 (srcInside a (i := 6) (by decide))
  have t23 := t24.out 23 (outInside a (i := 5) (by decide))
  have t22 := t23.read 22 (srcInside a (i := 5) (by decide))
  have t21 := t22.out 21 (outInside a (i := 4) (by decide))
  have t20 := t21.read 20 (srcInside a (i := 4) (by decide))
  have t19 := t20.out 19 (outInside a (i := 3) (by decide))
  have t18 := t19.read 18 (srcInside a (i := 3) (by decide))
  have t17 := t18.out 17 (outInside a (i := 2) (by decide))
  have t16 := t17.read 16 (srcInside a (i := 2) (by decide))
  have t15 := t16.out 15 (outInside a (i := 1) (by decide))
  have t14 := t15.read 14 (srcInside a (i := 1) (by decide))
  have t13 := t14.out 13 (outInside a (i := 0) (by decide))
  have t12 := t13.read 12 (srcInside a (i := 0) (by decide))
  have t11 := t12.skip 11
  have t10 := t11.skip 10
  have t9 := t10.skip 9
  have t8 := t9.skip 8
  have t7 := t8.skip 7
  have t6 := t7.skip 6
  have t5 := t6.skip 5
  have t4 := t5.tagRead 4 (a.credentials) (tagInside a)
  have t3 := t4.skip 3
  have t2 := t3.skip 2
  have t1 := t2.skip 1
  have t0 := t1.read 0 (amountInside a)
  exact t0
private theorem access {e : Env} {m : Lantern.Reference.Memory} {a : Args} (he : Entry m a)
    {l : List Event} (hs : Safe e a l (stepBound m a))
    (w : Bool) (q : Lantern.Reference.Address) (h : q ∈ dataBytes e w l) :
    if w then contract.writable m a q else contract.readable m a q := by
  obtain ⟨x,hx,hq⟩ := List.mem_flatMap.mp (List.mem_filter.mp h).1
  obtain ⟨hx,hw⟩ := List.mem_filter.mp hx
  rw [← beq_iff_eq.mp hw]
  obtain ⟨j,hj,rfl⟩ := List.mem_map.mp hq
  rcases hs.accesses _ hx with ⟨d,hd,rfl⟩ | ⟨d,n,hd,rfl⟩
  · exact hd.atByte he (List.mem_range.mp hj)
  · exact hd.atByte he (List.mem_range.mp hj)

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
  simp only [footprint,copyLog,tailLog,readLog,tagLog,writeLog,quiet,pcAt,hp.1,hp.2.2.2.2.2.1]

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

abbrev ControlTrace := Lantern.Reference.GetValidatorFromDeposit.ControlTrace machine controlExecution

theorem controlTrace : ControlTrace := by
  intro e₁ e₂ m₁ m₂ a f₁ f₂ pcs₁ pcs₂ he₁ he₂ ha₁ ha₂ hp hm ex₁ ex₂
  obtain ⟨_, hw₁, _⟩ := execution e₁ m₁ a he₁ ha₁
  obtain ⟨_, hw₂, _⟩ := execution e₂ m₂ a he₂ ha₂
  obtain ⟨t₁, hx₁, rfl⟩ := ex₁
  obtain ⟨t₂, hx₂, rfl⟩ := ex₂
  rw [(DWalk.unique hx₁ hw₁).2, (DWalk.unique hx₂ hw₂).2]
  exact congrArg (List.map Event.pc) (sameLog he₁ hp hm)

private def sampleArgs : Args := ⟨.minimal,.fulu,0x2000038,0x2010000,0x2020000,0x2040000⟩
private def sampleBase : Lantern.Reference.Address := 0x37b040
private def sampleProg : Program := .ofWords sampleBase (words true).toList
private def sampleData (_ : Lantern.Reference.Address) : BitVec 8 := 0
private def sampleMem : Arm64.Memory := {
  cells := fun p => if sampleBase.toNat ≤ p.toNat ∧ p.toNat < sampleBase.toNat + 164 then
    some (some Perm.rx, (sampleProg).code[(p - sampleBase).toNat]!)
    else some (some Perm.rw, sampleData p)
}
private def sampleEnv : Env := {
  state := {
    pc := sampleBase
    sp := 0x3000000
    regs := (((RegFile.empty.write 0 (addr sampleArgs.key)).write 1 (addr sampleArgs.credentials)).write 2 (addr sampleArgs.amount)).write 3 (addr sampleArgs.out)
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
  refine ⟨(sampleEnv), (sampleMem).read8, sampleArgs, ?_, ?_⟩
  · change Entry (sampleMem).read8 sampleArgs
    constructor
    all_goals first
      | (unfold Fits; decide)
      | (unfold Apart; decide)
      | (decide +kernel)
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
      change 0x2040000 ≤ q.toNat ∧ q.toNat < 0x2040000 + 128 at hq
      change 0x37b040 ≤ q.toNat ∧ q.toNat < 0x37b040 + 164 at h
      omega
    · intro q hq
      change 0x3000000 - 0 ≤ q.toNat ∧ q.toNat < 0x3000000 at hq
      omega
    · intro q hq
      change Within 0x2000038 48 q ∨ Within 0x2010000 32 q ∨ Within 0x2020000 8 q at hq
      unfold Within at hq
      exact ((samplePerm) q (by omega)).1
    · intro q hq
      change 0x2040000 ≤ q.toNat ∧ q.toNat < 0x2040000 + 128 at hq
      exact (samplePerm) q (by omega)


end Lantern.Proofs.ARM64.lantern_get_validator_from_deposit

namespace Lantern.ARM64.lantern_get_validator_from_deposit

abbrev machine := Lantern.Proofs.ARM64.lantern_get_validator_from_deposit.machine
abbrev stepBound := Lantern.Proofs.ARM64.lantern_get_validator_from_deposit.stepBound

theorem equal : Lantern.Reference.GetValidatorFromDeposit.spec.Equal .arm64 stepBound machine :=
  Lantern.Proofs.ARM64.lantern_get_validator_from_deposit.equal

theorem publicTrace : Lantern.Reference.GetValidatorFromDeposit.spec.PublicTrace machine :=
  Lantern.Proofs.ARM64.lantern_get_validator_from_deposit.publicTrace

theorem nonVacuity : ∃ e m a, Lantern.Reference.GetValidatorFromDeposit.spec.entry m a ∧ machine.admissible e m a :=
  Lantern.Proofs.ARM64.lantern_get_validator_from_deposit.nonVacuity

theorem controlTrace : Lantern.Proofs.ARM64.lantern_get_validator_from_deposit.ControlTrace :=
  Lantern.Proofs.ARM64.lantern_get_validator_from_deposit.controlTrace

end Lantern.ARM64.lantern_get_validator_from_deposit
