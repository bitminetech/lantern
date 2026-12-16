import LanternProofs.ARM64.lantern_seen_size.TailOps
import LanternProofs.ARM64.lantern_store_size.Execution
import LanternReference.GetMaxPayloadGasLimit
import LanternProofs.ProcessDepositRequest
import LanternModels.ARM64.lantern_process_deposit_requestImage
import LanternProofs.ARM64.lantern_app_store_slot.Loop

namespace Lantern.Proofs.ARM64.lantern_process_deposit_request

open Arm64 Lantern.Contract Lantern.Models Lantern.Models.ARM64
open Lantern.Reference Lantern.Reference.ProcessDepositRequest
open Lantern.Proofs.ARM64.Contract Lantern.Proofs.ARM64.Helpers Lantern.Proofs.ARM64.Helpers.Mem
open Lantern.Proofs.ARM64.lantern_app_store_slot
  (r get put load movZ regOp retInst event loadStep movZStep immOp subResult cmpStep subC subZ addRegStep subRegStep retStep
    getPutSame getPutOther getNext getPc pcAt advancePcAt pcForward)

set_option linter.unusedSimpArgs false
set_option maxHeartbeats 550000
set_option maxRecDepth 6144

private abbrev contract := spec


abbrev stepBound (_ : Lantern.Reference.Memory) (_ : Args) := 170

def words (p : Shape) := match p with
  | .mainnetE => lantern_process_deposit_request.words0
  | .mainnetF => lantern_process_deposit_request.words1
  | .mainnetG => lantern_process_deposit_request.words2
  | .minimalE => lantern_process_deposit_request.words3
  | .minimalF => lantern_process_deposit_request.words4
  | .minimalG => lantern_process_deposit_request.words5

def finishAt (p : Shape) := if p.first then 31 else 26
def lengthOf (p : Shape) := finishAt p + 3

private abbrev field (dst base : Nat) (off : BitVec 64) : Instr :=
  .ldr .W64 .X64 false (r dst) (.Offset (r base) off)


private abbrev publish (src : Reg) (base : Nat) (off : BitVec 64) : Instr :=
  .str .X64 src (.Offset (r base) off)
private abbrev high (dst n : Nat) : Instr :=
  .addSubImm .W64 .ADD (r dst) (r 0) (BitVec.ofNat 12 (n/4096)) true

def instruction (p : Shape) : Nat → Instr
  | 0 => high 14 (head p)
  | 1 => field 5 14 (addr (head p%4096))
  | 2 => field 9 14 (addr (head p%4096+8))
  | 3 => field 6 14 (addr (head p%4096+16))
  | 4 => .bitfield .W64 .UBFM (r 7) (r 9) p.bits 63
  | 5 => .cbz .W64 true (r 7) 24
  | 6 => movZ 7 192
  | 7 => .dataProc3 .W64 .MADD (r 5) (r 9) (r 7) (r 5)
  | 8 => regOp .SUB (r 6) (r 6) (r 5)
  | 9 => regOp .SUBS .xzr (r 6) (r 7)
  | 10 => .bCond .CS 12
  | 11 => movZ 0 1
  | 12 => retInst
  | 13 => immOp .ADD 9 9 1
  | 14 => publish (r 9) 14 (addr (head p%4096+8))
  | 15 => regOp .ADD (r 5) (r 0) (r 5)
  | 16 => immOp .ADD 8 1 0
  | 17 => movZ 7 23
  | 18 => field 10 8 0
  | 19 => publish (r 10) 5 0
  | 20 => immOp .ADD 5 5 8
  | 21 => immOp .ADD 8 8 8
  | 22 => immOp .SUB 7 7 1
  | 23 => .cbz .W64 true (r 7) (-20)
  | 24 => field 10 0 48
  | 25 => publish (r 10) 5 0
  | 26 => if p.first then field 10 14 (addr (head p%4096-48)) else publish .xzr 4 0
  | 27 => if p.first then immOp .ADD 10 10 1 else movZ 0 0
  | 28 => if p.first then .cbz .W64 true (r 10) 12 else retInst
  | 29 => field 10 8 0
  | 30 => publish (r 10) 14 (addr (head p%4096-48))
  | 31 => publish .xzr 4 0
  | 32 => movZ 0 0
  | 33 => retInst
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

private structure Ready (e : Env) (a : Args) (i : Nat) (s : State) : Prop where
  pc : s.pc = pcAt e i
  running : s.status = .Running
  mem : Stable e s.mem
  sp : s.sp = e.state.sp
  fp : floatingState s = floatingState e.state
  right : get s 0 = addr a.state
  out : get s 4 = addr a.out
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
    (dst base off p : Nat) (small : dst < 18 ∧ dst ≠ 0 ∧ dst ≠ 4)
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
  · refine ⟨advancePcAt (s := put s dst _) h.pc,h.running,h.mem,h.sp,h.fp,?_,?_,?_⟩
    · simp only [b,getNext,getPutOther _ _ _ _ (show 0#5 ≠ BitVec.ofNat 5 dst by
        intro eq;have h := congrArg BitVec.toNat eq;simp only [BitVec.toNat_ofNat] at h;omega),h.right]
    · simp only [b,getNext,getPutOther _ _ _ _ (show 4#5 ≠ BitVec.ofNat 5 dst by
        intro eq;have h := congrArg BitVec.toNat eq;simp only [BitVec.toNat_ofNat] at h;omega),h.out]
    · intro j lo up
      simp only [b,getNext,getPutOther _ _ _ _ (apartReg lo up (show dst < 18 by omega)),h.saved j lo up]

private theorem logicalStep {e : Env} {m : Lantern.Reference.Memory} {a : Args}
    (ha : admitted e m a) {s : State} {i : Nat} (h : Ready e a i s)
    (dst : Nat) (v : BitVec 64) (small : dst < 18 ∧ dst ≠ 0 ∧ dst ≠ 4)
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
  · refine ⟨advancePcAt (s := put s dst _) h.pc,h.running,h.mem,h.sp,h.fp,?_,?_,?_⟩
    · simp only [b,getNext,getPutOther _ _ _ _ (show 0#5 ≠ BitVec.ofNat 5 dst by
        intro eq;have h := congrArg BitVec.toNat eq;simp only [BitVec.toNat_ofNat] at h;omega),h.right]
    · simp only [b,getNext,getPutOther _ _ _ _ (show 4#5 ≠ BitVec.ofNat 5 dst by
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
  refine ⟨t,st,⟨advancePcAt (s := s.setMem _) h.pc,h.running,⟨loaded,?_,?_⟩,h.sp,h.fp,h.right,h.out,h.saved⟩,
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

private theorem finish1 {e : Env} {a : Args} {m : Lantern.Reference.Memory}
    (ha : admitted e m a) (b : State) (h : Ready e a 11 b)
    (ok : Post m a 1 b.mem.read8) : Runs e m a b [quiet e 11, quiet e 12] := by
  have pc := h.pc
  have loaded : e.prog.CodeLoaded b.mem := h.mem.loaded
  let d := (put b 0 1).advancePC
  let f := d.setPC (ret e)
  have pd : d.pc = pcAt e 12 := advancePcAt (s := put b 0 1) pc
  have saved (k : Nat) (lo : 18 ≤ k) (up : k ≤ 30) : get d k = get e.state k := by
    have same : get b k = get b k := rfl
    simp only [d,getNext,getPutOther _ _ _ _ (apartReg lo up (by decide : 0 < 18)),same]
    exact h.saved k lo up
  have last : e.prog.evalInst retInst d = f := by
    rw [retStep,saved 30 (by decide) (by decide)]
    rfl
  have fetched := fetch (s := d) (i := ⟨12,by cases shape a <;> decide⟩) ha.1 loaded pd
  change _ = some retInst at fetched
  have done := DWalk.last (s := d) (prog := e.prog) (mkEv := e.mkEvent) h.running
    fetched (by rfl) (by rw [last]; exact h.running)
  have obs : e.mkEvent retInst d = quiet e 12 := by
    rw [ha.1.mkEvent]
    exact Event.mk.injEq .. |>.mpr ⟨pd,h.sp,rfl,rfl⟩
  rw [last,obs] at done

  have third : Fragment e b d (quiet e 11) :=
    single ha.1 loaded h.running pc (by cases shape a <;> decide) (movZ 0 1) rfl rfl rfl
      (movZStep e.prog b 0 1) (Event.mk.injEq .. |>.mpr ⟨pc,h.sp,rfl,rfl⟩)
  refine ⟨f,third _ _ done,⟨⟨⟨rfl,h.sp,?_,?_⟩,h.fp⟩,h.running,?_,?_⟩,?_⟩
  · intro j lo up
    exact saved j (by omega) (by omega)
  · exact saved 18 (by decide) (by decide)
  · exact h.mem.perm
  · exact h.mem.lazyOk
  · simp only [f,d,getPc,getNext,getPutSame _ 0 _ (by decide)]
    exact ok



private theorem finish0 {e : Env} {a : Args} {m : Lantern.Reference.Memory}
    (ha : admitted e m a) (b : State) (h : Ready e a (finishAt (shape a)+1) b)
    (ok : Post m a 0 b.mem.read8) : Runs e m a b [quiet e (finishAt (shape a)+1), quiet e (finishAt (shape a)+2)] := by
  have pc := h.pc
  have loaded : e.prog.CodeLoaded b.mem := h.mem.loaded
  let d := (put b 0 0).advancePC
  let f := d.setPC (ret e)
  have pd : d.pc = pcAt e (finishAt (shape a)+2) := advancePcAt (s := put b 0 0) pc
  have saved (k : Nat) (lo : 18 ≤ k) (up : k ≤ 30) : get d k = get e.state k := by
    have same : get b k = get b k := rfl
    simp only [d,getNext,getPutOther _ _ _ _ (apartReg lo up (by decide : 0 < 18)),same]
    exact h.saved k lo up
  have last : e.prog.evalInst retInst d = f := by
    rw [retStep,saved 30 (by decide) (by decide)]
    rfl
  have fetched := fetch (s := d) (i := ⟨(finishAt (shape a)+2),by unfold lengthOf;omega⟩) ha.1 loaded pd
  rw [show instruction (shape a) (finishAt (shape a)+2) = retInst by cases shape a <;> rfl] at fetched
  have done := DWalk.last (s := d) (prog := e.prog) (mkEv := e.mkEvent) h.running
    fetched (by rfl) (by rw [last]; exact h.running)
  have obs : e.mkEvent retInst d = quiet e (finishAt (shape a)+2) := by
    rw [ha.1.mkEvent]
    exact Event.mk.injEq .. |>.mpr ⟨pd,h.sp,rfl,rfl⟩
  rw [last,obs] at done

  have third : Fragment e b d (quiet e (finishAt (shape a)+1)) :=
    single ha.1 loaded h.running pc (by unfold lengthOf;omega) (movZ 0 0)
      (by cases shape a <;> rfl) rfl rfl
      (movZStep e.prog b 0 0) (Event.mk.injEq .. |>.mpr ⟨pc,h.sp,rfl,rfl⟩)
  refine ⟨f,third _ _ done,⟨⟨⟨rfl,h.sp,?_,?_⟩,h.fp⟩,h.running,?_,?_⟩,?_⟩
  · intro j lo up
    exact saved j (by omega) (by omega)
  · exact saved 18 (by decide) (by decide)
  · exact h.mem.perm
  · exact h.mem.lazyOk
  · simp only [f,d,getPc,getNext,getPutSame _ 0 _ (by decide)]
    exact ok


def endLog (e : Env) (a : Args) :=
  let k := finishAt (shape a)
  [writeLog e k a.out, quiet e (k+1), quiet e (k+2)]

def indexLog (e : Env) (m : Lantern.Reference.Memory) (a : Args) :=
  if (shape a).first then
    readLog e 26 (indexPtr a) :: quiet e 27 ::
    quiet e 28 :: (if prior m a = 2^64-1 then readLog e 29 (a.deposit+184) :: writeLog e 30 (indexPtr a) :: endLog e a else endLog e a)
  else endLog e a

def slotLog (e : Env) (m : Lantern.Reference.Memory) (a : Args) :=
  readLog e 24 (a.state+48) :: writeLog e 25 (prev a+184) :: indexLog e m a

def loopLog (e : Env) (m : Lantern.Reference.Memory) (a : Args) (j : Nat) : Nat → List Event
  | 0 => slotLog e m a
  | n+1 => readLog e 18 (a.deposit+j) :: writeLog e 19 (prev a+j) ::
    quiet e 20 :: quiet e 21 :: quiet e 22 :: quiet e 23 ::
    loopLog e m a (j+8) n

def copyLog (e : Env) (m : Lantern.Reference.Memory) (a : Args) :=
  quiet e 13 :: writeLog e 14 (prevCount a) :: quiet e 15 ::
    quiet e 16 :: quiet e 17 :: loopLog e m a 0 23

def missLog (e : Env) := [quiet e 11,quiet e 12]

def roomLog (e : Env) (m : Lantern.Reference.Memory) (a : Args) :=
  quiet e 6 :: quiet e 7 ::
    quiet e 8 :: quiet e 9 :: quiet e 10 :: if 192 ≤ room a then copyLog e m a else missLog e

def footprint (e : Env) (m : Lantern.Reference.Memory) (a : Args) :=
  quiet e 0 :: readLog e 1 (base a) :: readLog e 2 (prevCount a) :: readLog e 3 (base a+16) ::
    quiet e 4 :: quiet e 5 :: if a.count >>> (shape a).bits = 0 then roomLog e m a else missLog e
private theorem predecessor (n : Nat) : addr (n+1) - 1 = addr n := by
  unfold addr
  rw [BitVec.ofNat_add]
  exact BitVec.add_sub_cancel ..

private theorem nz {n : Nat} (h : n < 2^64) : addr n ≠ 0 ↔ n ≠ 0 := by
  rw [Ne,← BitVec.toNat_inj,BitVec.toNat_ofNat,Nat.mod_eq_of_lt h,show (0 : Lantern.Reference.Address).toNat = 0 from rfl]


private theorem done {e : Env} {m : Lantern.Reference.Memory} {a : Args}
    (he : Entry m a) (ha : admitted e m a) (hit : sufficient a)
    (s : State) (h : Ready e a (finishAt (shape a)) s)
    (pref : Filled m a (expected m a) s.mem.read8) :
    Runs e m a s (endLog e a) := by
  obtain ⟨t,step,H,w,_⟩ := storeNext ha (s := s) h .xzr 4 0 a.out 0
    (by unfold lengthOf;omega) (by cases shape a <;> rfl) (by rw [h.out,BitVec.add_zero])
    rfl (by decide) he.outFits (fun _ hw => .inl hw)
  obtain ⟨f,walk,post⟩ := finish0 ha _ H (pref.finish he hit w)
  exact ⟨f,step _ _ walk,post⟩

private theorem indexStep {e : Env} {m : Lantern.Reference.Memory} {a : Args}
    (he : Entry m a) (ha : admitted e m a) (hit : sufficient a)
    (s26 : State) (H26 : Ready e a 26 s26)
    (pref : Filled m a (prior m a) s26.mem.read8)
    (ptr : get s26 14 = addr (a.state+head (shape a)/4096*4096))
    (src : get s26 8 = addr (a.deposit+184)) :
    Runs e m a s26 (indexLog e m a) := by
  unfold indexLog
  by_cases early : (shape a).first = true
  case neg =>
    rw [ite_eq_right early]
    apply done he ha hit s26 _ (pref.skipIndex (fun z => early z.1))
    rwa [finishAt,ite_eq_right early]
  rw [ite_eq_left early]
  have fit : Mutable a (indexPtr a) 8 := fixedInside he (by
    have := limits he
    unfold base indexPtr;omega)
  have low : 48 ≤ head (shape a)%4096 := by cases shape a <;> decide
  obtain ⟨step26,H27⟩ := readStep ha (s := s26) H26 10 14 (head (shape a)%4096-48) (indexPtr a)
    (by decide) (by cases shape a <;> decide) (by simp [instruction,early])
    (by rw [ptr,← BitVec.ofNat_add];unfold indexPtr;congr 1;omega) (fun _ hj => fit.inside.atByte he hj)
  rw [pref.idx.2] at step26 H27
  let s27 := (put s26 10 (addr (prior m a))).advancePC
  let s28 := (put s27 10 (addr (prior m a) + 1#64)).advancePC
  obtain ⟨step27,H28⟩ := logicalStep ha (s := s27) H27 10 (addr (prior m a) + 1#64)
    (by decide) (by cases shape a <;> decide) (immOp .ADD 10 10 1) (by simp [instruction,early]) (by
      change (put s27 10 (AddWithCarry64 (get s27 10) 1 false).1).advancePC = _
      rw [addWithCarry64_false_res];rfl)
    (Event.mk.injEq .. |>.mpr ⟨H27.pc,H27.sp,rfl,rfl⟩) rfl rfl
  have step28 : Fragment e s28 (if prior m a = 2^64-1 then s28.advancePC else s28.setPC (s28.pc+12))
      (quiet e 28) :=
    single ha.1 H28.mem.loaded H28.running H28.pc (by cases shape a <;> decide)
      (.cbz .W64 true (r 10) 12) (by simp [instruction,early]) rfl rfl (by
        change (if !(addr (prior m a) + 1#64 == 0) then s28.setPC (s28.pc+12) else s28.advancePC) = _
        simp only [Bool.not_eq_true',beq_eq_false_iff_ne,ne_eq,wrap _ (show prior m a < 2^64 from u64At_lt ..),ite_not])
      (Event.mk.injEq .. |>.mpr ⟨H28.pc,H28.sp,rfl,rfl⟩)
  by_cases eq : prior m a = 2^64-1
  · rw [ite_eq_left eq] at step28 ⊢
    let s29 := s28.advancePC
    have H29 : Ready e a 29 s29 := H28.follow
    obtain ⟨step29,H30⟩ := readStep ha (s := s29) H29 10 8 0 (a.deposit+184)
      (by decide) (by unfold lengthOf finishAt;rw [ite_eq_left early];decide) rfl
      (by change get s26 8 + 0#64 = _;rw [src,BitVec.add_zero])
      (fun _ hj => (currInside a (i := 184) (n := 8) (by decide)).atByte he hj)
    have eqv : u64At s29.mem.read8 (a.deposit+184) = index m a := pref.source he (bounds he hit)
    rw [eqv] at step29 H30
    let s30 := (put s29 10 (addr (index m a))).advancePC
    obtain ⟨s31,step30,H31,w,_⟩ := storeNext ha (s := s30) H30 (r 10) 14
      (head (shape a)%4096-48) (indexPtr a) (index m a)
      (by unfold lengthOf finishAt;rw [ite_eq_left early];decide) rfl
      (by change get s26 14 + _ = _; rw [ptr,← BitVec.ofNat_add];unfold indexPtr;congr 1;omega)
      rfl (u64At_lt ..) (fit.fits he) fit.wr
    have rest : Runs e m a s31 (endLog e a) := by
      apply done he ha hit _ _ (pref.updateIndex (bounds he hit) ⟨early,eq⟩ w)
      rwa [finishAt,ite_eq_left early]
    obtain ⟨f,walk,post⟩ := rest
    exact ⟨f,step26 _ _ (step27 _ _ (step28 _ _ (step29 _ _ (step30 _ _ (walk))))),post⟩
  · rw [ite_eq_right eq] at step28 ⊢
    have rest : Runs e m a (s28.setPC (s28.pc+12)) (endLog e a) := by
      apply done he ha hit (s28.setPC (s28.pc+12)) _ (pref.skipIndex (fun z => eq z.2))
      rw [finishAt,ite_eq_left early]
      exact H28.jump 12 (by decide)
    obtain ⟨f,walk,post⟩ := rest
    exact ⟨f,step26 _ _ (step27 _ _ (step28 _ _ (walk))),post⟩

private theorem slotStep {e : Env} {m : Lantern.Reference.Memory} {a : Args}
    (he : Entry m a) (ha : admitted e m a) (hit : sufficient a)
    (s24 : State) (H24 : Ready e a 24 s24)
    (pref : Prefix m a 184 (prior m a) s24.mem.read8)
    (dst : get s24 5 = addr (prev a+184))
    (src : get s24 8 = addr (a.deposit+184))
    (ptr : get s24 14 = addr (a.state+head (shape a)/4096*4096)) :
    Runs e m a s24 (slotLog e m a) := by
  have hb := bounds he hit
  have fit : Inside a (a.state+48) 8 := (fixedInside he (by
    have := limits he;unfold base;omega)).inside
  obtain ⟨step24,H25⟩ := readStep ha (s := s24) H24 10 0 48 (a.state+48)
    (by decide) (by cases shape a <;> decide) rfl (by rw [H24.right,← BitVec.ofNat_add])
    (fun _ hj => fit.atByte he hj)
  rw [pref.slotWord hb (by decide)] at step24 H25
  let s25 := (put s24 10 (addr (slot m a))).advancePC
  have last : Mutable a (prev a+184) 8 := prevInside hb (by decide)
  obtain ⟨s26,step25,H26,w,keep⟩ := storeNext ha (s := s25) H25 (r 10) 5 0
    (prev a+184) (slot m a) (by cases shape a <;> decide) rfl
    (by change get s24 5 + 0#64 = _;rw [dst,BitVec.add_zero])
    rfl (u64At_lt ..) (last.fits he) last.wr
  have rest := indexStep he ha hit _ H26 (pref.putSlot hb w)
    (by rw [keep];exact ptr) (by rw [keep];exact src)
  obtain ⟨f,walk,post⟩ := rest
  exact ⟨f,step24 _ _ (step25 _ _ (walk)),post⟩
private theorem copyLoop {e : Env} {m : Lantern.Reference.Memory} {a : Args}
    (he : Entry m a) (ha : admitted e m a) (hit : sufficient a)
    (n j : Nat) (lim : j+8*(n+1) = 184)
    (s18 : State) (H18 : Ready e a 18 s18)
    (pref : Prefix m a j (prior m a) s18.mem.read8) (ptr : get s18 5 = addr (prev a+j))
    (src : get s18 8 = addr (a.deposit+j)) (bptr : get s18 14 = addr (a.state+head (shape a)/4096*4096))
    (cnt : get s18 7 = addr (n+1)) :
    Runs e m a s18 (loopLog e m a j (n+1)) := by
  induction n using Nat.strongRecOn generalizing j s18 with
  | ind n ih =>
  rw [loopLog]
  have h := bounds he hit
  have inside : Inside a (a.deposit+j) 8 := currInside a (by omega)
  have dst : Mutable a (prev a+j) 8 := prevInside h (by omega)
  obtain ⟨step18,H19⟩ := readStep ha (s := s18) H18 10 8 0 (a.deposit+j)
    (by decide) (by cases shape a <;> decide) rfl (by rw [src,BitVec.add_zero]) (fun _ hj => inside.atByte he hj)
  let s19 := (put s18 10 (addr (u64At s18.mem.read8 (a.deposit+j)))).advancePC
  obtain ⟨s20,step19,H20,w,keep⟩ := storeNext ha (s := s19) H19 (r 10) 5 0 (prev a+j)
    (u64At s18.mem.read8 (a.deposit+j)) (by cases shape a <;> decide) rfl
    (by simp (config := {decide := true}) only [s19, getNext, getPutSame, getPutOther, getPc, getPS, ptr, BitVec.add_zero] <;> rfl)
    (by change get s19 10 = _;simp (config := {decide := true}) only [s19, getNext, getPutSame, getPutOther, getPc, getPS] <;> rfl)
    (u64At_lt ..) (dst.fits he) dst.wr
  have next := pref.copyWord h (by omega) w
  let s21 := (put s20 5 (addr (prev a+j+8))).advancePC
  obtain ⟨step20,H21⟩ := logicalStep ha (s := s20) H20 5 (addr (prev a+j+8))
    (by decide) (by cases shape a <;> decide) (immOp .ADD 5 5 8) rfl (by
      change (put s20 5 (AddWithCarry64 (get s20 5) 8 false).1).advancePC = _
      rw [addWithCarry64_false_res]
      have h : get s20 5 = addr (prev a+j) := by simp (config := {decide := true}) only [s19, getNext, getPutSame, getPutOther, getPc, getPS, keep, ptr] <;> rfl
      rw [h];simp only [addr,BitVec.ofNat_add];rfl)
    (Event.mk.injEq .. |>.mpr ⟨H20.pc,H20.sp,rfl,rfl⟩) rfl rfl
  let s22 := (put s21 8 (addr (a.deposit+j+8))).advancePC
  obtain ⟨step21,H22⟩ := logicalStep ha (s := s21) H21 8 (addr (a.deposit+j+8))
    (by decide) (by cases shape a <;> decide) (immOp .ADD 8 8 8) rfl (by
      change (put s21 8 (AddWithCarry64 (get s21 8) 8 false).1).advancePC = _
      rw [addWithCarry64_false_res]
      have h : get s21 8 = addr (a.deposit+j) := by simp (config := {decide := true}) only [s21, getNext, getPutSame, getPutOther, getPc, getPS, keep, s19, src] <;> rfl
      rw [h];simp only [addr,BitVec.ofNat_add];rfl)
    (Event.mk.injEq .. |>.mpr ⟨H21.pc,H21.sp,rfl,rfl⟩) rfl rfl
  let s23 := (put s22 7 (addr n)).advancePC
  obtain ⟨step22,H23⟩ := logicalStep ha (s := s22) H22 7 (addr n)
    (by decide) (by cases shape a <;> decide) (immOp .SUB 7 7 1) rfl (by
      change (put s22 7 (AddWithCarry64 (get s22 7) (~~~1) true).1).advancePC = _
      rw [subResult]
      have h : get s22 7 = addr (n+1) := by simp (config := {decide := true}) only [s22, s21, getNext, getPutSame, getPutOther, getPc, getPS, keep, s19, cnt] <;> rfl
      rw [h,predecessor])
    (Event.mk.injEq .. |>.mpr ⟨H22.pc,H22.sp,rfl,rfl⟩) rfl rfl
  have cn : get s23 7 = addr n := by simp (config := {decide := true}) only [s23, getNext, getPutSame, getPutOther, getPc, getPS] <;> rfl
  have step23 : Fragment e s23
      (if addr n ≠ 0 then s23.setPC (s23.pc+(-20)) else s23.advancePC) (quiet e 23) :=
    one (s := s23) (i := ⟨23,by cases shape a <;> decide⟩) ha.1 H23.mem.loaded H23.running H23.pc
      rfl rfl (by
        change (if !(get s23 7 == 0) then s23.setPC (s23.pc+(-20)) else s23.advancePC) = _
        simp only [cn, Bool.not_eq_true', beq_eq_false_iff_ne] <;> rfl)
      (Event.mk.injEq .. |>.mpr ⟨H23.pc,H23.sp,rfl,rfl⟩)
  have rest : Runs e m a (if addr n ≠ 0 then s23.setPC (s23.pc+(-20)) else s23.advancePC)
      (loopLog e m a (j+8) n) := by
    cases n with
    | zero =>
      rw [ite_eq_right (by decide),loopLog]
      have fin : j+8 = 184 := by omega
      apply slotStep he ha hit _ H23.follow (by rw [← fin];exact next)
      · rw [← fin];simp (config := {decide := true}) only [s23, s22, s21, getNext, getPutSame, getPutOther, getPc, getPS, keep, s19, getNext] <;> rfl
      · rw [← fin];simp (config := {decide := true}) only [s23, s22, s21, getNext, getPutSame, getPutOther, getPc, getPS, keep, s19, getNext] <;> rfl
      · simp (config := {decide := true}) only [s23, s22, s21, getNext, getPutSame, getPutOther, getPc, getPS, keep, s19, bptr] <;> rfl
    | succ k =>
      rw [ite_eq_left ((nz (by omega)).mpr (by omega))]
      apply ih k (by omega) (j+8) (by omega) _ (H23.jump (-20) (by decide)) next
      · simp (config := {decide := true}) only [s23, s22, s21, getNext, getPutSame, getPutOther, getPc, getPS, keep, s19, Nat.add_assoc] <;> rfl
      · simp (config := {decide := true}) only [s23, s22, s21, getNext, getPutSame, getPutOther, getPc, getPS, keep, s19, Nat.add_assoc] <;> rfl
      · simp (config := {decide := true}) only [s23, s22, s21, getNext, getPutSame, getPutOther, getPc, getPS, keep, s19, bptr] <;> rfl
      · simp (config := {decide := true}) only [s23, s22, s21, getNext, getPutSame, getPutOther, getPc, getPS, keep, s19, cn] <;> rfl
  obtain ⟨f,walk,post⟩ := rest
  exact ⟨f,step18 _ _ (step19 _ _ (step20 _ _ (step21 _ _ (step22 _ _ (step23 _ _ (walk)))))),post⟩

private theorem copy {e : Env} {m : Lantern.Reference.Memory} {a : Args}
    (he : Entry m a) (ha : admitted e m a) (hit : sufficient a)
    (s13 : State) (H13 : Ready e a 13 s13) (mem : s13.mem.read8 = m)
    (bptr : get s13 14 = addr (a.state+head (shape a)/4096*4096))
    (pr : get s13 5 = addr (destOff a)) (src : get s13 1 = addr a.deposit)
    (cnt : get s13 9 = addr a.count) :
    Runs e m a s13 (copyLog e m a) := by
  have lim := limits he
  have pi : Mutable a (prevCount a) 8 := fixedInside he (by unfold prevCount base;omega)
  let s14 := (put s13 9 (addr (a.count+1))).advancePC
  obtain ⟨step13,H14⟩ := logicalStep ha (s := s13) H13 9 (addr (a.count+1))
    (by decide) (by cases shape a <;> decide) (immOp .ADD 9 9 1) rfl (by
      change (put s13 9 (AddWithCarry64 (get s13 9) 1 false).1).advancePC = _
      rw [addWithCarry64_false_res,cnt];simp only [addr,BitVec.ofNat_add];rfl)
    (Event.mk.injEq .. |>.mpr ⟨H13.pc,H13.sp,rfl,rfl⟩) rfl rfl
  obtain ⟨s15,step14,H15,w,k15⟩ := storeNext ha (s := s14) H14 (r 9) 14
    (head (shape a)%4096+8) (prevCount a) (a.count+1)
    (by cases shape a <;> decide) rfl
    (by change get s13 14 + _ = _;rw [bptr,← BitVec.ofNat_add];unfold prevCount base;congr 1;omega)
    rfl (by omega) (pi.fits he) pi.wr
  change Write s13.mem.read8 _ _ _ at w
  rw [mem] at w
  have pref := start (bounds he hit) w
  let s16 := (put s15 5 (addr (prev a))).advancePC
  obtain ⟨step15,H16⟩ := logicalStep ha (s := s15) H15 5 (addr (prev a))
    (by decide) (by cases shape a <;> decide) (regOp .ADD (r 5) (r 0) (r 5)) rfl (by
      rw [addRegStep,H15.right,k15]
      change (put s15 5 (addr a.state + get s13 5)).advancePC = _
      rw [pr,← BitVec.ofNat_add];rfl)
    (Event.mk.injEq .. |>.mpr ⟨H15.pc,H15.sp,rfl,rfl⟩) rfl rfl
  let s17 := (put s16 8 (addr a.deposit)).advancePC
  obtain ⟨step16,H17⟩ := logicalStep ha (s := s16) H16 8 (addr a.deposit)
    (by decide) (by cases shape a <;> decide) (immOp .ADD 8 1 0) rfl (by
      change (put s16 8 (AddWithCarry64 (get s16 1) 0#64 false).1).advancePC = _
      rw [addWithCarry64_false_res,BitVec.add_zero]
      simp (config := {decide := true}) only [s16, getNext, getPutSame, getPutOther, getPc, getPS, k15, s14, src] <;> rfl)
    (Event.mk.injEq .. |>.mpr ⟨H16.pc,H16.sp,rfl,rfl⟩) rfl rfl
  let s18 := (put s17 7 (addr 23)).advancePC
  obtain ⟨step17,H18⟩ := logicalStep ha (s := s17) H17 7 (addr 23)
    (by decide) (by cases shape a <;> decide) (movZ 7 23) rfl (by
      rfl)
    (Event.mk.injEq .. |>.mpr ⟨H17.pc,H17.sp,rfl,rfl⟩) rfl rfl
  have rest : Runs e m a s18 (loopLog e m a 0 23) := by
    apply copyLoop he ha hit 22 0 (by decide) _ H18 pref
    · simp (config := {decide := true}) only [s18, s17, s16, getNext, getPutSame, getPutOther, getPc, getPS, k15, s14, pr, Nat.add_zero] <;> rfl
    · simp (config := {decide := true}) only [s18, s17, s16, getNext, getPutSame, getPutOther, getPc, getPS, k15, s14, src, Nat.add_zero] <;> rfl
    · simp (config := {decide := true}) only [s18, s17, s16, getNext, getPutSame, getPutOther, getPc, getPS, k15, s14, bptr, Nat.add_zero] <;> rfl
    · simp (config := {decide := true}) only [s18, s17, s16, getNext, getPutSame, getPutOther, getPc, getPS, k15, s14, cnt, Nat.add_zero] <;> rfl
  obtain ⟨f,walk,post⟩ := rest
  exact ⟨f,step13 _ _ (step14 _ _ (step15 _ _ (step16 _ _ (step17 _ _ (walk))))),post⟩
private theorem subNat {x y : Nat} (h : y ≤ x) : addr x - addr y = addr (x-y) := by
  have eq : addr (x-y) + addr y = addr x := by rw [← BitVec.ofNat_add,Nat.sub_add_cancel h]
  exact (congrArg (fun v => v - addr y) eq.symm).trans (BitVec.add_sub_cancel ..)


private theorem checkRoom {e : Env} {m : Lantern.Reference.Memory} {a : Args}
    (he : Entry m a) (ha : admitted e m a)
    (ok : a.count >>> (shape a).bits = 0)
    (s6 : State) (H6 : Ready e a 6 s6) (mem : s6.mem.read8 = m)
    (bptr : get s6 14 = addr (a.state+head (shape a)/4096*4096))
    (pr : get s6 5 = addr a.start) (src : get s6 1 = addr a.deposit)
    (cnt : get s6 9 = addr a.count) (last : get s6 6 = addr a.next) :
    Runs e m a s6 (roomLog e m a) := by
  unfold roomLog
  have lim := limits he
  let s7 := (put s6 7 (addr 192)).advancePC
  obtain ⟨step6,H7⟩ := logicalStep ha (s := s6) H6 7 (addr 192)
    (by decide) (by cases shape a <;> decide) (movZ 7 192) rfl (by
      rfl)
    (Event.mk.injEq .. |>.mpr ⟨H6.pc,H6.sp,rfl,rfl⟩) rfl rfl
  let s8 := (put s7 5 (addr (destOff a))).advancePC
  obtain ⟨step7,H8⟩ := logicalStep ha (s := s7) H7 5 (addr (destOff a))
    (by decide) (by cases shape a <;> decide) (.dataProc3 .W64 .MADD (r 5) (r 9) (r 7) (r 5)) rfl (by
      change (put s7 5 (get s7 5 + get s7 9 * get s7 7)).advancePC = _
      simp (config := {decide := true}) only [s7, getNext, getPutSame, getPutOther, getPc, getPS, pr, cnt, destOff, addr, BitVec.ofNat_mul, BitVec.ofNat_add] <;> rfl)
    (Event.mk.injEq .. |>.mpr ⟨H7.pc,H7.sp,rfl,rfl⟩) rfl rfl
  let s9 := (put s8 6 (addr (room a))).advancePC
  obtain ⟨step8,H9⟩ := logicalStep ha (s := s8) H8 6 (addr (room a))
    (by decide) (by cases shape a <;> decide) (regOp .SUB (r 6) (r 6) (r 5)) rfl (by
      rw [subRegStep]
      have h : destOff a ≤ a.next := by omega
      simp (config := {decide := true}) only [s8, s7, getNext, getPutSame, getPutOther, getPc, getPS, last, subNat h, room] <;> rfl)
    (Event.mk.injEq .. |>.mpr ⟨H8.pc,H8.sp,rfl,rfl⟩) rfl rfl
  let s10 := (s9.setPState (AddWithCarry64 (addr (room a)) (~~~(addr 192)) true).2).advancePC
  have step9 : Fragment e s9 s10 (quiet e 9) :=
    single ha.1 H9.mem.loaded H9.running H9.pc (by cases shape a <;> decide)
      (regOp .SUBS .xzr (r 6) (r 7)) rfl rfl rfl
      (by rw [cmpStep];rfl) (Event.mk.injEq .. |>.mpr ⟨H9.pc,H9.sp,rfl,rfl⟩)
  have H10 : Ready e a 10 s10 := H9.flags _
  have step10 : Fragment e s10 (if 192 ≤ room a then s10.setPC (s10.pc+12) else s10.advancePC)
      (quiet e 10) :=
    single ha.1 H10.mem.loaded H10.running H10.pc (by cases shape a <;> decide)
      (.bCond .CS 12) rfl rfl rfl (by
        change (if ConditionHolds .CS (AddWithCarry64 (addr (room a)) (~~~(addr 192)) true).2 then
          s10.setPC (s10.pc+12) else s10.advancePC) = _
        have small : room a < 2^64 := by unfold room;unfold destOff at *;omega
        simp only [ConditionHolds,subC,decide_eq_true_eq,BitVec.toNat_ofNat,
          Nat.mod_eq_of_lt small,Nat.mod_eq_of_lt (by decide : 192 < 2^64)])
      (Event.mk.injEq .. |>.mpr ⟨H10.pc,H10.sp,rfl,rfl⟩)
  by_cases fit : 192 ≤ room a
  · rw [ite_eq_left fit] at step10 ⊢
    let s13 := s10.setPC (s10.pc+12)
    have rest : Runs e m a s13 (copyLog e m a) := by
      apply copy he ha ((enough he).mpr ⟨ok,fit⟩) _ (H10.jump 12 (by decide)) mem
      · simp (config := {decide := true}) only [s10, s9, s8, s7, getNext, getPutSame, getPutOther, getPc, getPS, s13, bptr] <;> rfl
      · simp (config := {decide := true}) only [s10, s9, s8, s7, getNext, getPutSame, getPutOther, getPc, getPS, s13, pr] <;> rfl
      · simp (config := {decide := true}) only [s10, s9, s8, s7, getNext, getPutSame, getPutOther, getPc, getPS, s13, src] <;> rfl
      · simp (config := {decide := true}) only [s10, s9, s8, s7, getNext, getPutSame, getPutOther, getPc, getPS, s13, cnt] <;> rfl
    obtain ⟨f,walk,post⟩ := rest
    exact ⟨f,step6 _ _ (step7 _ _ (step8 _ _ (step9 _ _ (step10 _ _ (walk))))),post⟩
  · rw [ite_eq_right fit] at step10 ⊢
    have bad : Post m a 1 s6.mem.read8 := by
      rw [mem];exact postError (fun h => fit ((enough he).mp h).2)
    obtain ⟨f,walk,post⟩ := finish1 ha _ H10.follow bad
    exact ⟨f,step6 _ _ (step7 _ _ (step8 _ _ (step9 _ _ (step10 _ _ (walk))))),post⟩
theorem execution (e : Env) (m : Lantern.Reference.Memory) (a : Args)
    (he : Entry m a) (ha : admitted e m a) :
    Runs e m a e.state (footprint e m a) := by
  let s0 := e.state
  have H0 : Ready e a 0 s0 :=
    ⟨by simpa [s0,pcAt,ha.1.offset] using ha.2.pc,ha.2.running,
      ⟨ha.2.loaded,fun _ => rfl,fun _ h => h⟩,rfl,rfl,
      ha.2.argRegs 0 (by simp [argsList]),ha.2.argRegs 4 (by simp [argsList]),fun _ _ _ => rfl⟩
  have mem : s0.mem.read8 = m := funext ha.2.memory
  have src : get s0 1 = addr a.deposit := ha.2.argRegs 1 (by simp [argsList])
  have lim := limits he
  unfold footprint
  let s1 := (put s0 14 (addr (a.state+head (shape a)/4096*4096))).advancePC
  obtain ⟨step0,H1⟩ := logicalStep ha (s := s0) H0 14 (addr (a.state+head (shape a)/4096*4096))
    (by decide) (by cases shape a <;> decide) (high 14 (head (shape a))) rfl (by
      have eq : ∀ p, e.prog.evalInst (high 14 (head p)) s0 =
          (put s0 14 (get s0 0 + addr (head p/4096*4096))).advancePC := by
        intro p; cases p <;> simp [Program.evalInst,execInstWithSvc,evalAddSub,State.writeReg,
          State.readReg,addWithCarry64_false_res] <;> rfl
      rw [eq,H0.right,← BitVec.ofNat_add])
    (Event.mk.injEq .. |>.mpr ⟨H0.pc,H0.sp,rfl,rfl⟩) rfl rfl
  obtain ⟨step1,H2⟩ := readStep ha (s := s1) H1 5 14 (head (shape a)%4096) (base a)
    (by decide) (by cases shape a <;> decide) rfl (by
      have v : get s1 14 = addr (a.state+head (shape a)/4096*4096) := by simp (config := {decide := true}) only [s1, getNext, getPutSame, getPutOther, getPc, getPS] <;> rfl
      rw [v,← BitVec.ofNat_add];congr 1;simp only [prevCount,base];omega)
    (fun _ hj => ((fixedInside he (by simp only [prevCount,base];omega)).inside : Inside a (base a) 8).atByte he hj)
  have val1 : u64At s1.mem.read8 (base a) = a.start := by change u64At s0.mem.read8 _ = _;rw [mem];exact (headerEq he).1
  rw [val1] at step1 H2
  let s2 := (put s1 5 (addr (a.start))).advancePC
  obtain ⟨step2,H3⟩ := readStep ha (s := s2) H2 9 14 (head (shape a)%4096+8) (prevCount a)
    (by decide) (by cases shape a <;> decide) rfl (by
      have v : get s2 14 = addr (a.state+head (shape a)/4096*4096) := by simp (config := {decide := true}) only [s2, s1, getNext, getPutSame, getPutOther, getPc, getPS] <;> rfl
      rw [v,← BitVec.ofNat_add];congr 1;simp only [prevCount,base];omega)
    (fun _ hj => ((fixedInside he (by simp only [prevCount,base];omega)).inside : Inside a (prevCount a) 8).atByte he hj)
  have val2 : u64At s2.mem.read8 (prevCount a) = a.count := by change u64At s0.mem.read8 _ = _;rw [mem];exact (headerEq he).2.1
  rw [val2] at step2 H3
  let s3 := (put s2 9 (addr (a.count))).advancePC
  obtain ⟨step3,H4⟩ := readStep ha (s := s3) H3 6 14 (head (shape a)%4096+16) (base a+16)
    (by decide) (by cases shape a <;> decide) rfl (by
      have v : get s3 14 = addr (a.state+head (shape a)/4096*4096) := by simp (config := {decide := true}) only [s3, s2, s1, getNext, getPutSame, getPutOther, getPc, getPS] <;> rfl
      rw [v,← BitVec.ofNat_add];congr 1;simp only [prevCount,base];omega)
    (fun _ hj => ((fixedInside he (by simp only [prevCount,base];omega)).inside : Inside a (base a+16) 8).atByte he hj)
  have val3 : u64At s3.mem.read8 (base a+16) = a.next := by change u64At s0.mem.read8 _ = _;rw [mem];exact (headerEq he).2.2
  rw [val3] at step3 H4
  let s4 := (put s3 6 (addr (a.next))).advancePC
  let s5 := (put s4 7 (addr (a.count >>> (shape a).bits))).advancePC
  obtain ⟨step4,H5⟩ := logicalStep ha (s := s4) H4 7 (addr (a.count >>> (shape a).bits))
    (by decide) (by cases shape a <;> decide) (.bitfield .W64 .UBFM (r 7) (r 9) (shape a).bits 63) rfl (by
      have sh : ∀ p : Shape, e.prog.evalInst
          (.bitfield .W64 .UBFM (r 7) (r 9) p.bits 63) s4 =
          (put s4 7 (get s4 9 >>> p.bits)).advancePC := by
        intro p; cases p <;> rfl
      rw [sh,show get s4 9 = addr a.count from rfl,shiftNat he])
    (Event.mk.injEq .. |>.mpr ⟨H4.pc,H4.sp,rfl,rfl⟩) rfl rfl
  have step5 : Fragment e s5 (if a.count >>> (shape a).bits = 0 then s5.advancePC else
        s5.setPC (s5.pc+24)) (quiet e 5) :=
    single ha.1 H5.mem.loaded H5.running H5.pc (by cases shape a <;> decide)
      (.cbz .W64 true (r 7) 24) rfl rfl rfl (by
        change (if !(addr (a.count >>> (shape a).bits) == 0) then s5.setPC (s5.pc+24)
          else s5.advancePC) = _
        simp only [Bool.not_eq_true',beq_eq_false_iff_ne,ne_eq,shifted he,ite_not])
      (Event.mk.injEq .. |>.mpr ⟨H5.pc,H5.sp,rfl,rfl⟩)
  by_cases ok : a.count >>> (shape a).bits = 0
  · rw [ite_eq_left ok] at step5 ⊢
    have rest : Runs e m a s5.advancePC (roomLog e m a) := by
      apply checkRoom he ha ok _ H5.follow mem
      · rfl
      · rfl
      · exact src
      · rfl
      · rfl
    obtain ⟨f,walk,post⟩ := rest
    exact ⟨f,step0 _ _ (step1 _ _ (step2 _ _ (step3 _ _ (step4 _ _ (step5 _ _ (walk)))))),post⟩
  · rw [ite_eq_right ok] at step5 ⊢
    have bad : Post m a 1 s0.mem.read8 := by
      rw [mem];exact postError (fun h => ok ((enough he).mp h).1)
    obtain ⟨f,walk,post⟩ := finish1 ha _ (H5.jump 24 (by decide)) bad
    exact ⟨f,step0 _ _ (step1 _ _ (step2 _ _ (step3 _ _ (step4 _ _ (step5 _ _ (walk)))))),post⟩
structure Safe (e : Env) (a : Args) (l : List Event) (fuel : Nat) : Prop where
  sp : ∀ ev ∈ l, ev.low = e.state.sp
  silent : calls e l = []
  accesses : ∀ x ∈ l.flatMap Event.accesses,
    (∃ p, (p = a.out ∨ Mutable a p 8) ∧ x = ⟨true,addr p,8⟩) ∨
      (∃ p, Inside a p 8 ∧ x = ⟨false,addr p,8⟩)
  steps : l.length ≤ fuel

private theorem Safe.add {e : Env} {a : Args} {l : List Event} {fuel : Nat}
    (h : Safe e a l fuel) (i : Nat) (xs : List DataAccess)
    (ok : ∀ x ∈ xs, (∃ p, (p = a.out ∨ Mutable a p 8) ∧ x = ⟨true,addr p,8⟩) ∨
      (∃ p, Inside a p 8 ∧ x = ⟨false,addr p,8⟩)) :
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
    (h : Safe e a l fuel) (i : Nat) {p : Nat} (ok : p = a.out ∨ Mutable a p 8) :
    Safe e a (writeLog e i p :: l) (fuel+1) :=
  h.add i _ (fun _ hx => Or.inl ⟨p,ok,List.mem_singleton.mp hx⟩)


private theorem Safe.read {e : Env} {a : Args} {l : List Event} {fuel : Nat}
    (h : Safe e a l fuel) (i : Nat) {p : Nat} (ok : Inside a p 8) :
    Safe e a (readLog e i p :: l) (fuel+1) :=
  h.add i _ (fun _ hx => Or.inr ⟨p,ok,List.mem_singleton.mp hx⟩)
private theorem Safe.raise {e : Env} {a : Args} {l : List Event} {u v : Nat}
    (h : Safe e a l u) (le : u ≤ v) : Safe e a l v :=
  ⟨h.sp,h.silent,h.accesses,Nat.le_trans h.steps le⟩




theorem safety (e : Env) (m : Lantern.Reference.Memory) (a : Args) (he : Entry m a) :
    Safe e a (footprint e m a) (stepBound m a) := by
  have nil : Safe e a [] 0 := ⟨by simp,rfl,by simp,by simp⟩
  let k := finishAt (shape a)
  have tail : Safe e a (endLog e a) 3 :=
    ((nil.skip (k+2)).skip (k+1)).out k (.inl rfl)
  have lim := limits he
  have h30 : Mutable a (indexPtr a) 8 := fixedInside he (by unfold base indexPtr;omega)
  have h26 := h30.inside
  have h29 := currInside a (i := 184) (n := 8) (by decide)
  have idx : Safe e a (indexLog e m a) 8 := by
    unfold indexLog
    split
    · split
      · exact (((((tail.out 30 (.inr h30)).read 29 h29).skip 28).skip 27).read 26 h26)
      · exact ((((tail.skip 28).skip 27).read 26 h26)).raise (by decide)
    · exact tail.raise (by decide)
  have h1 : Inside a (base a) 8 := (fixedInside he (by unfold base;omega)).inside
  have h14 : Mutable a (prevCount a) 8 := fixedInside he (by unfold prevCount base;omega)
  have h2 := h14.inside
  have h3 : Inside a (base a+16) 8 := (fixedInside he (by unfold base;omega)).inside
  have h24 : Inside a (a.state+48) 8 := (fixedInside he (by unfold base;omega)).inside
  have copySafe (hit : sufficient a) : Safe e a (copyLog e m a) 153 := by
    have hb := bounds he hit
    have loop (j n : Nat) (lim : j+8*n = 184) : Safe e a (loopLog e m a j n) (10+6*n) := by
      induction n generalizing j with
      | zero =>
        have h25 : Mutable a (prev a+184) 8 := prevInside hb (by decide)
        exact ((idx.out 25 (.inr h25)).read 24 h24)
      | succ n ih =>
        rw [loopLog]
        have h18 : Inside a (a.deposit+j) 8 := currInside a (by omega)
        have h19 : Mutable a (prev a+j) 8 := prevInside hb (by omega)
        have r := ih (j+8) (by omega)
        exact (((((((r.skip 23).skip 22).skip 21).skip 20).out 19 (.inr h19)).read 18 h18)).raise (by omega)
    have r := loop 0 23 (by decide)
    exact (((((r.skip 17).skip 16).skip 15).out 14 (.inr h14)).skip 13)
  have miss : Safe e a (missLog e) 2 := ((nil.skip 12).skip 11)
  have r : Safe e a (if a.count >>> (shape a).bits = 0 then roomLog e m a else missLog e) 158 := by
    split
    · next ok =>
      unfold roomLog
      split
      · next fit =>
        have c := copySafe ((enough he).mpr ⟨ok,fit⟩)
        exact (((((c.skip 10).skip 9).skip 8).skip 7).skip 6)
      · exact ((((((miss.skip 10).skip 9).skip 8).skip 7).skip 6)).raise (by decide)
    · exact miss.raise (by decide)
  exact (((((((r.skip 5).skip 4).read 3 h3).read 2 h2).read 1 h1).skip 0)).raise (by unfold stepBound; decide)

private theorem access {e : Env} {m : Lantern.Reference.Memory} {a : Args} (he : Entry m a)
    {l : List Event} (hs : Safe e a l (stepBound m a))
    (w : Bool) (q : Lantern.Reference.Address) (h : q ∈ dataBytes e w l) :
    if w then contract.writable m a q else contract.readable m a q := by
  obtain ⟨x,hx,hq⟩ := List.mem_flatMap.mp (List.mem_filter.mp h).1
  obtain ⟨hx,hw⟩ := List.mem_filter.mp hx
  rw [← beq_iff_eq.mp hw]
  obtain ⟨j,hj,rfl⟩ := List.mem_map.mp hq
  rcases hs.accesses _ hx with ⟨d,hd,rfl⟩ | ⟨d,hd,rfl⟩
  · rcases hd with rfl|hd
    · exact Or.inl (addr_within_sub he.outFits (by decide : 0+8 ≤ 8) (List.mem_range.mp hj))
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
    rollback out, fun _ => rfl, ?_, ?_, hs.steps, rfl⟩, retOk.1⟩
  · intro c hc
    change c ∈ calls e trace at hc
    rw [hs.silent] at hc
    exact (List.not_mem_nil hc).elim
  · exact Nat.le_of_eq (stackUse_eq_zero_of_sp e _ hs.sp)


private theorem sameLog {e₁ e₂ : Env} {m₁ m₂ : Lantern.Reference.Memory} {a : Args}
    (he : Entry m₁ a) (hp : SamePublic e₁ e₂)
    (hm : ∀ p, contract.readable m₁ a p → ¬contract.secret m₁ a p → m₁ p = m₂ p) :
    footprint e₁ m₁ a = footprint e₂ m₂ a := by
  have p := samePrior he (fun q h => hm q h (fun x => x))
  have loop (j i : Nat) : loopLog e₁ m₁ a j i = loopLog e₂ m₂ a j i := by
    induction i generalizing j with
    | zero => simp only [loopLog,slotLog,indexLog,endLog,p,writeLog,readLog,quiet,pcAt,hp.1,hp.2.2.2.2.2.1]
    | succ i ih => simp only [loopLog,ih,quiet,readLog,writeLog,pcAt,hp.1,hp.2.2.2.2.2.1]
  simp only [footprint,roomLog,copyLog,missLog,loop,readLog,writeLog,quiet,pcAt,hp.1,hp.2.2.2.2.2.1]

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

abbrev ControlTrace := Lantern.Reference.ProcessDepositRequest.ControlTrace machine controlExecution

theorem controlTrace : ControlTrace := by
  intro e₁ e₂ m₁ m₂ a f₁ f₂ pcs₁ pcs₂ he₁ he₂ ha₁ ha₂ hp hm ex₁ ex₂
  obtain ⟨_, hw₁, _⟩ := execution e₁ m₁ a he₁ ha₁
  obtain ⟨_, hw₂, _⟩ := execution e₂ m₂ a he₂ ha₂
  obtain ⟨t₁, hx₁, rfl⟩ := ex₁
  obtain ⟨t₂, hx₂, rfl⟩ := ex₂
  rw [(DWalk.unique hx₁ hw₁).2, (DWalk.unique hx₂ hw₂).2]
  exact congrArg (List.map Event.pc) (sameLog he₁ hp hm)

private def sampleArgs : Args := ⟨⟨.minimal,.fulu,0x2000038,0x2010000,0x8000,0x4000,0,0x4000⟩,0x2020000,0x2030000,0x2040000,1928,8⟩
private def sampleBase : Lantern.Reference.Address := 0x37b040
private def sampleProg : Program := .ofWords sampleBase (words .minimalF).toList
private def sampleData (p : Lantern.Reference.Address) : BitVec 8 :=
  if p.toNat = 0x2000039 then 128 else if p.toNat = 0x20028f1 ∨ p.toNat = 0x2002901 then 64 else
  if p.toNat = 0x2030000 then 8 else 0
private def sampleMem : Arm64.Memory := {
  cells := fun p => if sampleBase.toNat ≤ p.toNat ∧ p.toNat < sampleBase.toNat + 116 then
    some (some Perm.rx, (sampleProg).code[(p - sampleBase).toNat]!)
    else some (some Perm.rw, sampleData p)
}
private def sampleEnv : Env := {
  state := {
    pc := sampleBase
    sp := 0x3000000
    regs := ((((RegFile.empty.write 0 (addr sampleArgs.state)).write 1 (addr sampleArgs.deposit)).write 2 (addr sampleArgs.config)).write 3 (addr sampleArgs.scratch)).write 4 (addr sampleArgs.out)
    mem := (sampleMem)
    status := .Running
  }
  prog := (sampleProg)
  base := sampleBase
  textBytes := 116
  calleeName := fun _ => ""
  mkEvent := event
  stackBytes := 0
  entryOffset := 0
}

private theorem sampleLoaded : (sampleProg).CodeLoaded (sampleMem) := by
  unfold Program.CodeLoaded
  refine ⟨by decide, by decide, ?_⟩
  intro i hi
  change i < 116 at hi
  have hp : (sampleBase + addr i).toNat = 0x37b040 + i := by
    rw [BitVec.toNat_add, BitVec.toNat_ofNat, show sampleBase.toNat = 0x37b040 from rfl,
      Nat.mod_eq_of_lt (by omega : i < 2 ^ 64), Nat.mod_eq_of_lt (by omega)]
  have hi' : (sampleBase + addr i - sampleBase).toNat = i := by
    rw [show sampleBase + addr i - sampleBase = addr i by bv_omega]
    rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]
  have hc : (sampleMem).cells (sampleBase + addr i) = some (some Perm.rx, (sampleProg).code[i]) := by
    simp only [sampleMem, hp, show sampleBase.toNat = 0x37b040 from rfl, hi']
    rw [ite_eq_left (by omega : 0x37b040 ≤ 0x37b040 + i ∧ 0x37b040 + i < 0x37b040 + 116),
      getElem!_pos (sampleProg).code i hi]
  change (sampleMem).read8 (sampleBase + addr i) = _ ∧ (sampleMem).perm (sampleBase + addr i) = some Perm.rx ∧
    (sampleMem).isLazyFree (sampleBase + addr i) = false
  simp [Arm64.Memory.read8, Arm64.Memory.perm, Arm64.Memory.isLazyFree, hc] <;> exact ⟨rfl, rfl⟩

private theorem samplePerm (q : Lantern.Reference.Address) (hq : 0x37b040 + 116 ≤ q.toNat) :
    (sampleMem).canRead q 1 = true ∧ (sampleMem).canWrite q 1 = true := by
  have hc : (sampleMem).cells q = some (some Perm.rw, sampleData q) := by
    change (if 0x37b040 ≤ q.toNat ∧ q.toNat < 0x37b040 + 116 then _ else _) = _
    rw [ite_eq_right (by omega : ¬(0x37b040 ≤ q.toNat ∧ q.toNat < 0x37b040 + 116))]
  simp only [Arm64.Memory.canRead, Arm64.Memory.canWrite, Arm64.Memory.allPerm, Arm64.Memory.allNoLazyFree,
    Arm64.Memory.perm, Arm64.Memory.isLazyFree, hc]
  exact ⟨rfl, rfl⟩

theorem nonVacuity : ∃ e m a, contract.entry m a ∧ (machine).admissible e m a := by
  refine ⟨(sampleEnv), (sampleMem).read8, sampleArgs, ?_, ?_⟩
  · change Entry (sampleMem).read8 sampleArgs
    constructor
    · constructor <;> first | (unfold Fits;decide) | (unfold Apart;decide) | decide +kernel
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
      | 0 | 1 | 2 | 3 | 4 => rfl
      | _ + 5 => change _ < 5 at hi; omega
    · intro q hq
      change 0x3000000 - 0 ≤ q.toNat ∧ q.toNat < 0x3000000 at hq
      omega
    · intro q hq h
      change (0x2040000 ≤ q.toNat ∧ q.toNat < 0x2040000 + 8) ∨ (0x2000038 ≤ q.toNat ∧ q.toNat < 0x2000038 + 0x8000) at hq
      change 0x37b040 ≤ q.toNat ∧ q.toNat < 0x37b040 + 116 at h
      omega
    · intro q hq
      change 0x3000000 - 0 ≤ q.toNat ∧ q.toNat < 0x3000000 at hq
      omega
    · intro q hq
      change (0x2000038 ≤ q.toNat ∧ q.toNat < 0x2000038 + 0x8000) ∨ (0x2010000 ≤ q.toNat ∧ q.toNat < 0x2010000 + 192) at hq
      exact ((samplePerm) q (by omega)).1
    · intro q hq
      change (0x2040000 ≤ q.toNat ∧ q.toNat < 0x2040000 + 8) ∨ (0x2000038 ≤ q.toNat ∧ q.toNat < 0x2000038 + 0x8000) at hq
      exact (samplePerm) q (by omega)


end Lantern.Proofs.ARM64.lantern_process_deposit_request

namespace Lantern.ARM64.lantern_process_deposit_request

abbrev machine := Lantern.Proofs.ARM64.lantern_process_deposit_request.machine
abbrev stepBound := Lantern.Proofs.ARM64.lantern_process_deposit_request.stepBound

theorem equal : Lantern.Reference.ProcessDepositRequest.spec.Equal .arm64 stepBound machine :=
  Lantern.Proofs.ARM64.lantern_process_deposit_request.equal

theorem publicTrace : Lantern.Reference.ProcessDepositRequest.spec.PublicTrace machine :=
  Lantern.Proofs.ARM64.lantern_process_deposit_request.publicTrace

theorem nonVacuity : ∃ e m a, Lantern.Reference.ProcessDepositRequest.spec.entry m a ∧ machine.admissible e m a :=
  Lantern.Proofs.ARM64.lantern_process_deposit_request.nonVacuity

theorem controlTrace : Lantern.Proofs.ARM64.lantern_process_deposit_request.ControlTrace :=
  Lantern.Proofs.ARM64.lantern_process_deposit_request.controlTrace

end Lantern.ARM64.lantern_process_deposit_request
