import LanternProofs.ARM64.lantern_node_size.Steps
import LanternReference.EpochReset
import LanternProofs.ARM64.lantern_seen_size.TailOps
import LanternProofs.ARM64.lantern_store_size.Execution
import LanternReference.GetMaxPayloadGasLimit
import LanternProofs.AppDvDatagram
import LanternModels.ARM64.lantern_app_dv_datagramImage
import LanternProofs.ARM64.lantern_app_store_slot.Loop

namespace Lantern.Proofs.ARM64.lantern_app_dv_datagram

open Lantern.Proofs.SeenSize (addr_exact)
open Lantern.Proofs.AppDvDatagram
open Lantern.Reference.EpochReset (Write)
open Lantern.Proofs.ARM64.lantern_seen_size (lsr lsl add adds cbnz)
open Arm64 Lantern.Contract Lantern.Models Lantern.Models.ARM64
open Lantern.Reference Lantern.Reference.AppDvDatagram
open Lantern.Proofs.ARM64.Contract Lantern.Proofs.ARM64.Helpers Lantern.Proofs.ARM64.Helpers.Mem
open Lantern.Proofs.ARM64.lantern_app_store_slot
  (r get put load movZ regOp retInst event loadStep movZStep immOp subResult cmpStep subC subZ addRegStep subRegStep retStep
    getPutSame getPutOther getNext getPc pcAt advancePcAt pcForward)

set_option linter.unusedSimpArgs false
set_option maxHeartbeats 3800000
set_option maxRecDepth 6144

private abbrev contract := spec

abbrev stepBound (_ : Lantern.Reference.Memory) (a : Args) := 64+8*a.bytes
abbrev Shape := Preset
abbrev shape (a : Args) := a.preset
def instWords (_ : Shape) := lantern_app_dv_datagram.words0
def lengthOf (_ : Shape) := 47

private abbrev field (dst base : Nat) (off : BitVec 64) : Instr :=
  .ldr .W64 .X64 false (r dst) (.Offset (r base) off)

private abbrev publish (src : Reg) (base : Nat) (off : BitVec 64) : Instr :=
  .str .X64 src (.Offset (r base) off)

def instruction (_ : Shape) : Nat → Instr
  | 0 => field 9 0 8
  | 1 => .addSubImm .W64 .SUBS .xzr (r 9) 24 false
  | 2 => .bCond .NE 156
  | 3 => field 9 0 16
  | 4 => field 10 1 0
  | 5 => regOp .SUBS .xzr (r 9) (r 10)
  | 6 => .bCond .NE 140
  | 7 => field 9 0 56
  | 8 => .addSubImm .W64 .SUBS .xzr (r 9) 1280 false
  | 9 => .bCond .HI 112
  | 10 => field 11 0 0
  | 11 => immOp .SUB 11 11 8
  | 12 => field 13 2 16
  | 13 => field 9 2 0
  | 14 => immOp .SUB 9 9 24
  | 15 => regOp .SUB (r 9) (r 9) (r 13)
  | 16 => regOp .SUBS .xzr (r 9) (r 11)
  | 17 => .bCond .CC 112
  | 18 => regOp .ADD (r 14) (r 2) (r 13)
  | 19 => immOp .ADD 14 14 24
  | 20 => publish (r 11) 14 0
  | 21 => movZ 9 1
  | 22 => publish (r 9) 14 8
  | 23 => field 9 0 32
  | 24 => publish (r 9) 14 16
  | 25 => field 9 0 24
  | 26 => publish (r 9) 14 24
  | 27 => movZ 15 32
  | 28 => regOp .ADD (r 12) (r 0) (r 15)
  | 29 => field 9 12 8
  | 30 => regOp .ADD (r 16) (r 14) (r 15)
  | 31 => publish (r 9) 16 0
  | 32 => immOp .ADD 15 15 8
  | 33 => regOp .SUBS .xzr (r 15) (r 11)
  | 34 => .bCond .NE (-24)
  | 35 => regOp .ADD (r 13) (r 13) (r 11)
  | 36 => publish (r 13) 2 16
  | 37 => movZ 9 1
  | 38 => publish (r 9) 3 0
  | 39 => movZ 0 0
  | 40 => retInst
  | 41 => movZ 9 0
  | 42 => publish (r 9) 3 0
  | 43 => movZ 0 0
  | 44 => retInst
  | 45 => movZ 0 1
  | 46 => retInst
  | _ => retInst

theorem decoded (p : Shape) (i : Fin (lengthOf p)) : decode (instWords p)[i.val]! = some (instruction p i.val) := by
  cases p <;> decide +revert

def program (e : Env) (p : Shape) : Program := .ofWords e.base (instWords p).toList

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
  have ix : i.val < (instWords p).size := by cases p <;> exact i.isLt
  simpa only [getElem!_pos (instWords p) i.val ix] using decoded p i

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
    Nat.mod_eq_of_lt (SeenSize.u64At_lt b.read8 p)]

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
  have fetched := fetch (s := d) (i := ⟨40,by unfold lengthOf;decide⟩) ha.1 loaded pd
  rw [show instruction (shape a) 40 = retInst by rfl] at fetched
  have done := DWalk.last (s := d) (prog := e.prog) (mkEv := e.mkEvent) h.running
    fetched (by rfl) (by rw [last]; exact h.running)
  have obs : e.mkEvent retInst d = quiet e 40 := by
    rw [ha.1.mkEvent]
    exact Event.mk.injEq .. |>.mpr ⟨pd,h.sp,rfl,rfl⟩
  rw [last,obs] at done

  have third : Fragment e b d (quiet e 39) :=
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
private theorem finish43 {e : Env} {a : Args} {m : Lantern.Reference.Memory}
    (ha : admitted e m a) (b : State) (h : Ready e a 43 b)
    (ok : Post m a 0 b.mem.read8) : Runs e m a b [quiet e 43, quiet e 44] := by
  have pc := h.pc
  have loaded : e.prog.CodeLoaded b.mem := h.mem.loaded
  let d := (put b 0 0).advancePC
  let f := d.setPC (ret e)
  have pd : d.pc = pcAt e 44 := advancePcAt (s := put b 0 0) pc
  have saved (k : Nat) (lo : 18 ≤ k) (up : k ≤ 30) : get d k = get e.state k := by
    have same : get b k = get b k := rfl
    simp only [d,getNext,getPutOther _ _ _ _ (apartReg lo up (by decide : 0 < 18)),same]
    exact h.saved k lo up
  have last : e.prog.evalInst retInst d = f := by
    rw [retStep,saved 30 (by decide) (by decide)]
    rfl
  have fetched := fetch (s := d) (i := ⟨44,by unfold lengthOf;decide⟩) ha.1 loaded pd
  rw [show instruction (shape a) 44 = retInst by rfl] at fetched
  have done := DWalk.last (s := d) (prog := e.prog) (mkEv := e.mkEvent) h.running
    fetched (by rfl) (by rw [last]; exact h.running)
  have obs : e.mkEvent retInst d = quiet e 44 := by
    rw [ha.1.mkEvent]
    exact Event.mk.injEq .. |>.mpr ⟨pd,h.sp,rfl,rfl⟩
  rw [last,obs] at done

  have third : Fragment e b d (quiet e 43) :=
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
private theorem finish45 {e : Env} {a : Args} {m : Lantern.Reference.Memory}
    (ha : admitted e m a) (b : State) (h : Ready e a 45 b)
    (ok : Post m a 1 b.mem.read8) : Runs e m a b [quiet e 45, quiet e 46] := by
  have pc := h.pc
  have loaded : e.prog.CodeLoaded b.mem := h.mem.loaded
  let d := (put b 0 1).advancePC
  let f := d.setPC (ret e)
  have pd : d.pc = pcAt e 46 := advancePcAt (s := put b 0 1) pc
  have saved (k : Nat) (lo : 18 ≤ k) (up : k ≤ 30) : get d k = get e.state k := by
    have same : get b k = get b k := rfl
    simp only [d,getNext,getPutOther _ _ _ _ (apartReg lo up (by decide : 0 < 18)),same]
    exact h.saved k lo up
  have last : e.prog.evalInst retInst d = f := by
    rw [retStep,saved 30 (by decide) (by decide)]
    rfl
  have fetched := fetch (s := d) (i := ⟨46,by unfold lengthOf;decide⟩) ha.1 loaded pd
  rw [show instruction (shape a) 46 = retInst by rfl] at fetched
  have done := DWalk.last (s := d) (prog := e.prog) (mkEv := e.mkEvent) h.running
    fetched (by rfl) (by rw [last]; exact h.running)
  have obs : e.mkEvent retInst d = quiet e 46 := by
    rw [ha.1.mkEvent]
    exact Event.mk.injEq .. |>.mpr ⟨pd,h.sp,rfl,rfl⟩
  rw [last,obs] at done

  have third : Fragment e b d (quiet e 45) :=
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
theorem condBranch (p : Program) (s : State) (cc : CondCode) (disp : BitVec 64)
    (take : Bool) (hc : ConditionHolds cc s.pstate = take) :
    p.evalInst (.bCond cc disp) s = s.setPC (if take then s.pc + disp else s.pc + 4) := by
  cases take <;> simp [put,State.writeReg,Program.evalInst, execInstWithSvc, State.advancePC, State.setPC, hc]


private theorem thenRun {e : Env} {a : Args} {m : Lantern.Reference.Memory} {b t : State}
    {ev : Event} {l : List Event} (st : Fragment e b t ev) (rest : Runs e m a t l) :
    Runs e m a b (ev :: l) := by
  obtain ⟨f,walk,post⟩ := rest
  exact ⟨f,st _ _ walk,post⟩

private theorem subZero (x y : BitVec 64) : x-y = 0 ↔ x = y := by bv_omega

private theorem compareNE {x y : Nat} (hx : x < 2^64) (hy : y < 2^64) :
    ConditionHolds .NE (AddWithCarry64 (addr x) (~~~(addr y)) true).2 = decide (x ≠ y) := by
  change (!(AddWithCarry64 (addr x) (~~~(addr y)) true).2.z) = _
  rw [subZ]
  apply Bool.eq_iff_iff.mpr
  simp only [Bool.not_eq_true',beq_eq_false_iff_ne,decide_eq_true_eq,ne_eq,subZero,natEq _ _ hx hy]

private theorem compareLT {x y : Nat} (hx : x < 2^64) (hy : y < 2^64) :
    ConditionHolds .CC (AddWithCarry64 (addr x) (~~~(addr y)) true).2 = decide (x < y) := by
  change (!(AddWithCarry64 (addr x) (~~~(addr y)) true).2.c) = _
  rw [subC,BitVec.toNat_ofNat,BitVec.toNat_ofNat,Nat.mod_eq_of_lt hx,Nat.mod_eq_of_lt hy]
  by_cases h : x < y
  · rw [decide_eq_false (Nat.not_le.mpr h), decide_eq_true h]; rfl
  · rw [decide_eq_true (Nat.le_of_not_lt h), decide_eq_false h]; rfl


private theorem ifNonzero (p : Program) (s : State) (rd : Nat) (disp : BitVec 64)
    {x : Nat} (value : get s rd = addr x) (bound : x < 2^64) :
    p.evalInst (.cbz .W64 true (r rd) disp) s =
      s.setPC (if decide (x ≠ 0) then s.pc + disp else s.pc + 4) := by
  have h : s.readReg64 (r rd) = addr x := value
  have eq : addr x = 0#64 ↔ x = 0 := natEq _ _ bound (show 0 < 2^64 by decide)
  by_cases hz : x = 0 <;> simp [Program.evalInst,execInstWithSvc,State.readReg,h,eq,hz,State.advancePC,State.setPC]


private theorem immSub (p : Program) (s : State) (d : Nat) (v : BitVec 12) :
    p.evalInst (immOp .SUB d d v) s =
      (put s d (get s d - v.zeroExtend 64)).advancePC := by
  simp [Program.evalInst, execInstWithSvc, evalAddSub, State.writeReg, State.readReg, subResult]

private theorem immAdd (p : Program) (s : State) (d b : Nat) (v : BitVec 12) :
    p.evalInst (immOp .ADD d b v) s =
      (put s d (get s b + v.zeroExtend 64)).advancePC := by
  simp [Program.evalInst, execInstWithSvc, evalAddSub, State.writeReg, State.readReg, addWithCarry64_false_res]

private theorem kindCmp (p : Program) (s : State) (v : BitVec 12) :
    p.evalInst (.addSubImm .W64 .SUBS .xzr (r 9) v false) s =
      (s.setPState (AddWithCarry64 (get s 9) (~~~(v.zeroExtend 64)) true).2).advancePC := by
  simp [Program.evalInst,execInstWithSvc,evalAddSub,State.readReg,State.writeReg,State.writeReg64]

variable {m : Lantern.Reference.Memory} {a : Args} {e : Env} {i j n : Nat} {tail : List Event}

private theorem condHI (x y : BitVec 64) :
    ConditionHolds .HI (AddWithCarry64 x (~~~y) true).2 = decide (y.toNat < x.toNat) := by
  simp only [ConditionHolds, subC, subZ]
  apply Bool.eq_iff_iff.mpr
  simp
  bv_omega

def hit (e : Env) (a : Args) : List Event := quiet e 37 :: writeLog e 38 (a.flag) :: quiet e 39 :: quiet e 40 :: []
def miss (e : Env) (a : Args) : List Event := quiet e 41 :: writeLog e 42 (a.flag) :: quiet e 43 :: quiet e 44 :: []
def short (e : Env) : List Event := quiet e 45 :: quiet e 46 :: []

def copyLog (e : Env) (a : Args) : Nat → Nat → List Event
  | _, 0 => quiet e 35 :: writeLog e 36 (a.out+16) :: hit e a
  | i, n+1 => quiet e 28 :: readLog e 29 (src a i) :: quiet e 30 :: writeLog e 31 (dest a i) :: quiet e 32 :: quiet e 33 :: quiet e 34 :: copyLog e a (i+1) n

def appendLog (e : Env) (a : Args) :=
  quiet e 18 :: quiet e 19 :: writeLog e 20 (dest a 0) :: quiet e 21 :: writeLog e 22 (dest a 1) :: readLog e 23 (a.event+32) :: writeLog e 24 (dest a 2) :: readLog e 25 (a.event+24) :: writeLog e 26 (dest a 3) :: quiet e 27 :: copyLog e a 4 (words a-4)

def roomLog (e : Env) (a : Args) :=
  readLog e 10 (a.event+0) :: quiet e 11 :: readLog e 12 (a.out+16) :: readLog e 13 (a.out+0) :: quiet e 14 :: quiet e 15 :: quiet e 16 :: quiet e 17 :: if ¬Room a then short e else appendLog e a

def sizeLog (e : Env) (a : Args) :=
  readLog e 7 (a.event+56) :: quiet e 8 :: quiet e 9 :: if 1280 < a.size then hit e a else roomLog e a

def socketLog (e : Env) (a : Args) :=
  readLog e 3 (a.event+16) :: readLog e 4 (a.socket) :: quiet e 5 :: quiet e 6 :: if a.source ≠ a.target then miss e a else sizeLog e a

def footprint (e : Env) (a : Args) :=
  readLog e 0 (a.event+8) :: quiet e 1 :: quiet e 2 :: if a.kind ≠ 24 then miss e a else socketLog e a

private theorem safeHit (e : Env) (m : Lantern.Reference.Memory) (a : Args)
    (he : Entry m a) : Safe e a (hit e a) 4 := by
  have nil : Safe e a [] 0 := ⟨by simp,rfl,by simp,by simp⟩
  exact ((((nil.skip 40).skip 39).io 38 true (a.flag) 8 (flagCell he).permit).skip 37)

private theorem safeCopy (e : Env) (m : Lantern.Reference.Memory) (a : Args)
    (he : Entry m a) (yes : Wanted a) (ok : Room a)
    {i n : Nat} (sum : i+n = words a) :
    Safe e a (copyLog e a i n) (6+7*n) := by
  have k := yes.1.1
  induction n generalizing i with
  | zero =>
    have finish := safeHit e m a he
    exact ((finish.io 36 true (a.out+16) 8 (usedCell he yes ok).permit).skip 35)
  | succ n ih =>
    have hi : i < words a := by omega
    have rest := ih (i := i+1) (by omega)
    exact (((((((rest.skip 34).skip 33).skip 32).io 31 true (dest a i) 8 (destCell he yes ok hi).permit).skip 30).io 29 false (src a i) 8 (srcCell he k hi).permit).skip 28).raise (by omega)

theorem safety (e : Env) (m : Lantern.Reference.Memory) (a : Args) (he : Entry m a) :
    Safe e a (footprint e a) (stepBound m a) := by
  have nil : Safe e a [] 0 := ⟨by simp,rfl,by simp,by simp⟩
  have fail : Safe e a (miss e a) 4 := ((((nil.skip 44).skip 43).io 42 true (a.flag) 8 (flagCell he).permit).skip 41)
  unfold footprint stepBound
  by_cases no : a.kind ≠ 24
  · rw [ite_eq_left no]
    exact (((fail.skip 2).skip 1).io 0 false (a.event+8) 8 (eventCell he 8 (by decide) he.extent).permit).raise (by omega)
  rw [ite_eq_right no,socketLog]
  have k : a.kind = 24 := Classical.byContradiction no
  by_cases diff : a.source ≠ a.target
  · rw [ite_eq_left diff]
    exact (((((((fail.skip 6).skip 5).io 4 false (a.socket) 8 (socketCell he).permit).io 3 false (a.event+16) 8 (eventCell he 16 (by decide) (by have := bodyRoom he k;omega)).permit).skip 2).skip 1).io 0 false (a.event+8) 8 (eventCell he 8 (by decide) he.extent).permit).raise (by omega)
  rw [ite_eq_right diff,sizeLog]
  by_cases large : 1280 < a.size
  · rw [ite_eq_left large]
    have finish := safeHit e m a he
    exact ((((((((((finish.skip 9).skip 8).io 7 false (a.event+56) 8 (eventCell he 56 (by decide) (bodyRoom he k)).permit).skip 6).skip 5).io 4 false (a.socket) 8 (socketCell he).permit).io 3 false (a.event+16) 8 (eventCell he 16 (by decide) (by have := bodyRoom he k;omega)).permit).skip 2).skip 1).io 0 false (a.event+8) 8 (eventCell he 8 (by decide) he.extent).permit).raise (by omega)
  rw [ite_eq_right large,roomLog]
  by_cases bad : ¬Room a
  · rw [ite_eq_left bad]
    exact ((((((((((((((((((((nil.skip 46).skip 45).skip 17).skip 16).skip 15).skip 14).io 13 false (a.out+0) 8 (header he 0 (by decide)).permit).io 12 false (a.out+16) 8 (header he 16 (by decide)).permit).skip 11).io 10 false (a.event+0) 8 (eventCell he 0 (by decide) (by have := he.extent;omega)).permit).skip 9).skip 8).io 7 false (a.event+56) 8 (eventCell he 56 (by decide) (bodyRoom he k)).permit).skip 6).skip 5).io 4 false (a.socket) 8 (socketCell he).permit).io 3 false (a.event+16) 8 (eventCell he 16 (by decide) (by have := bodyRoom he k;omega)).permit).skip 2).skip 1).io 0 false (a.event+8) 8 (eventCell he 8 (by decide) he.extent).permit).raise (by omega)
  rw [ite_eq_right bad,appendLog]
  have yes : Wanted a := ⟨⟨k,Classical.byContradiction diff⟩,Nat.le_of_not_lt large⟩
  have ok : Room a := Classical.byContradiction bad
  have span := he.span k
  have len := width a
  have rest := safeCopy e m a he yes ok (i := 4) (n := words a-4) (by unfold words;omega)
  exact ((((((((((((((((((((((((((((rest.skip 27).io 26 true (dest a 3) 8 (destCell he yes ok (by unfold words;omega)).permit).io 25 false (a.event+24) 8 (eventCell he 24 (by decide) (by have := bodyRoom he k;omega)).permit).io 24 true (dest a 2) 8 (destCell he yes ok (by unfold words;omega)).permit).io 23 false (a.event+32) 8 (eventCell he 32 (by decide) (by have := bodyRoom he k;omega)).permit).io 22 true (dest a 1) 8 (destCell he yes ok (by unfold words;omega)).permit).skip 21).io 20 true (dest a 0) 8 (destCell he yes ok (by unfold words;omega)).permit).skip 19).skip 18).skip 17).skip 16).skip 15).skip 14).io 13 false (a.out+0) 8 (header he 0 (by decide)).permit).io 12 false (a.out+16) 8 (header he 16 (by decide)).permit).skip 11).io 10 false (a.event+0) 8 (eventCell he 0 (by decide) (by have := he.extent;omega)).permit).skip 9).skip 8).io 7 false (a.event+56) 8 (eventCell he 56 (by decide) (bodyRoom he k)).permit).skip 6).skip 5).io 4 false (a.socket) 8 (socketCell he).permit).io 3 false (a.event+16) 8 (eventCell he 16 (by decide) (by have := bodyRoom he k;omega)).permit).skip 2).skip 1).io 0 false (a.event+8) 8 (eventCell he 8 (by decide) he.extent).permit).raise (by omega)

private theorem sameLog {e₁ e₂ : Env} {a : Args} (hp : SamePublic e₁ e₂) :
    footprint e₁ a = footprint e₂ a := by
  have same (i n : Nat) : copyLog e₁ a i n = copyLog e₂ a i n := by
    induction n generalizing i with
    | zero => simp only [copyLog,hit,readLog,writeLog,quiet,pcAt,hp.1,hp.2.2.2.2.2.1]
    | succ n ih =>
      rw [copyLog,copyLog,ih]
      simp only [readLog,writeLog,quiet,pcAt,hp.1,hp.2.2.2.2.2.1]
  simp only [footprint,socketLog,sizeLog,roomLog,short,miss,hit,appendLog,same,readLog,writeLog,quiet,pcAt,hp.1,hp.2.2.2.2.2.1]

private theorem consume (ha : admitted e m a) (he : Entry m a)
    (s37 : State) (H37 : Ready e a 37 s37) (flag : get s37 3 = addr a.flag)
    (post : ∀ f, Write s37.mem.read8 a.flag 1 f → Post m a 0 f) :
    Runs e m a s37 (hit e a) := by
  let s38 := (put s37 9 (addr 1)).advancePC
  obtain ⟨step37,H38⟩ := logicalStep ha (s := s37) H37 9 (addr 1)
    (by decide) (by unfold lengthOf;decide) (movZ 9 1) rfl (by
      rw [movZStep];rfl)
    (Event.mk.injEq .. |>.mpr ⟨H37.pc,H37.sp,rfl,rfl⟩) rfl rfl
  have W38 : Output a (a.flag) := flagCell he
  obtain ⟨s39,step38,H39,w38,regs39⟩ := storeNext ha (s := s38) H38 (r 9) 3 0 (a.flag)
    (1) (by unfold lengthOf;decide) rfl (by rw [show get s38 3 = _ from flag,← BitVec.ofNat_add,Nat.add_zero]) (rfl) (by decide) W38.fit W38.allow
  exact thenRun step37 (thenRun step38 (finish39 ha s39 H39 (post _ w38)))

private theorem ignoreEvent (ha : admitted e m a) (he : Entry m a)
    (s41 : State) (H41 : Ready e a 41 s41) (flag : get s41 3 = addr a.flag)
    (post : ∀ f, Write s41.mem.read8 a.flag 0 f → Post m a 0 f) :
    Runs e m a s41 (miss e a) := by
  let s42 := (put s41 9 (addr 0)).advancePC
  obtain ⟨step41,H42⟩ := logicalStep ha (s := s41) H41 9 (addr 0)
    (by decide) (by unfold lengthOf;decide) (movZ 9 0) rfl (by
      rw [movZStep];rfl)
    (Event.mk.injEq .. |>.mpr ⟨H41.pc,H41.sp,rfl,rfl⟩) rfl rfl
  have W42 : Output a (a.flag) := flagCell he
  obtain ⟨s43,step42,H43,w42,regs43⟩ := storeNext ha (s := s42) H42 (r 9) 3 0 (a.flag)
    (0) (by unfold lengthOf;decide) rfl (by rw [show get s42 3 = _ from flag,← BitVec.ofNat_add,Nat.add_zero]) (rfl) (by decide) W42.fit W42.allow
  exact thenRun step41 (thenRun step42 (finish43 ha s43 H43 (post _ w42)))

private theorem publishSize (ha : admitted e m a) (he : Entry m a) (yes : Wanted a) (ok : Room a)
    (s35 : State) (H35 : Ready e a 35 s35)
    (c : Copied m s35.mem.read8 a (words a))
    (out : get s35 2 = addr a.out) (flag : get s35 3 = addr a.flag)
    (used : get s35 13 = addr a.used) (len : get s35 11 = addr (record a)) :
    Runs e m a s35 (copyLog e a i 0) := by
  let s36 := (put s35 13 (addr (a.used+record a))).advancePC
  obtain ⟨step35,H36⟩ := logicalStep ha (s := s35) H35 13 (addr (a.used+record a))
    (by decide) (by unfold lengthOf;decide) (regOp .ADD (r 13) (r 13) (r 11)) rfl (by
      rw [addRegStep,used,len,← BitVec.ofNat_add])
    (Event.mk.injEq .. |>.mpr ⟨H35.pc,H35.sp,rfl,rfl⟩) rfl rfl
  have W36 : Output a (a.out+16) := usedCell he yes ok
  obtain ⟨s37,step36,H37,w36,regs37⟩ := storeNext ha (s := s36) H36 (r 13) 2 16 (a.out+16)
    (a.used+record a) (by unfold lengthOf;decide) rfl (by rw [show get s36 2 = _ from out,← BitVec.ofNat_add]) (rfl) (he.usedBound ok) W36.fit W36.allow
  exact thenRun step35 (thenRun step36 (consume ha he s37 H37 ((regs37 3).trans flag) (fun _ w => c.finish he yes ok w36 w)))

private theorem copy (ha : admitted e m a) (he : Entry m a) (yes : Wanted a) (ok : Room a)
    (n : Nat) (sum : i+(n+1) = words a) (lo : 4 ≤ i)
    (s28 : State) (H28 : Ready e a 28 s28) (c : Copied m s28.mem.read8 a i)
    (event : get s28 0 = addr a.event) (out : get s28 2 = addr a.out)
    (flag : get s28 3 = addr a.flag) (used : get s28 13 = addr a.used)
    (len : get s28 11 = addr (record a)) (start : get s28 14 = addr (dst a))
    (idx : get s28 15 = addr (i*8)) :
    Runs e m a s28 (copyLog e a i (n+1)) := by
  have k := yes.1.1
  induction n using Nat.strongRecOn generalizing i s28 with
  | ind n ih =>
  have hi : i < words a := by omega
  let s29 := (put s28 12 (addr (a.event + i*8))).advancePC
  obtain ⟨step28,H29⟩ := logicalStep ha (s := s28) H28 12 (addr (a.event + i*8))
    (by decide) (by unfold lengthOf;decide) (regOp .ADD (r 12) (r 0) (r 15)) rfl (by
      rw [addRegStep,event,idx,← BitVec.ofNat_add])
    (Event.mk.injEq .. |>.mpr ⟨H28.pc,H28.sp,rfl,rfl⟩) rfl rfl
  obtain ⟨step29,H30⟩ := readStep ha (s := s29) H29 9 12 8 (src a i) (by decide)
    (by unfold lengthOf;decide) rfl (by rw [show get s29 12 = addr (a.event + i*8) from rfl,← BitVec.ofNat_add];rfl) (srcCell he k hi).permit
  have read29 : u64At s29.mem.read8 (src a i) = u64At m (src a i) := by
    exact loadSource c he k ok hi
  rw [read29] at step29 H30
  let s30 := (put s29 9 (addr (u64At m (src a i)))).advancePC
  let s31 := (put s30 16 (addr (dest a i))).advancePC
  obtain ⟨step30,H31⟩ := logicalStep ha (s := s30) H30 16 (addr (dest a i))
    (by decide) (by unfold lengthOf;decide) (regOp .ADD (r 16) (r 14) (r 15)) rfl (by
      rw [addRegStep,show get s30 14 = _ from start,show get s30 15 = _ from idx,← BitVec.ofNat_add];rfl)
    (Event.mk.injEq .. |>.mpr ⟨H30.pc,H30.sp,rfl,rfl⟩) rfl rfl
  have W31 : Output a (dest a i) := destCell he yes ok hi
  obtain ⟨s32,step31,H32,w31,regs32⟩ := storeNext ha (s := s31) H31 (r 9) 16 0 (dest a i)
    (u64At m (src a i)) (by unfold lengthOf;decide) rfl (by rw [show get s31 16 = addr (dest a i) from rfl,← BitVec.ofNat_add,Nat.add_zero]) (rfl) (SeenSize.u64At_lt _ _) W31.fit W31.allow
  let s33 := (put s32 15 (addr ((i+1)*8))).advancePC
  obtain ⟨step32,H33⟩ := logicalStep ha (s := s32) H32 15 (addr ((i+1)*8))
    (by decide) (by unfold lengthOf;decide) (immOp .ADD 15 15 8) rfl (by
      rw [immAdd,regs32,show get s31 15 = _ from idx,show (8 : BitVec 12).zeroExtend 64 = addr 8 from rfl,addEight])
    (Event.mk.injEq .. |>.mpr ⟨H32.pc,H32.sp,rfl,rfl⟩) rfl rfl
  let s34 := (s33.setPState (AddWithCarry64 (get s33 15) (~~~(get s33 11)) true).2).advancePC
  have H34 := H33.flags (AddWithCarry64 (get s33 15) (~~~(get s33 11)) true).2
  have step33 : Fragment e s33 s34 (quiet e 33) :=
    single ha.1 H33.mem.loaded H33.running H33.pc (by unfold lengthOf;decide)
    (regOp .SUBS .xzr (r 15) (r 11)) rfl rfl rfl (cmpStep _ _ _ _) (Event.mk.injEq .. |>.mpr ⟨H33.pc,H33.sp,rfl,rfl⟩)
  have cond34 : ConditionHolds .NE s34.pstate = decide (i+1 < words a) := by
    change ConditionHolds _ (AddWithCarry64 (get s33 15) (~~~(get s33 11)) true).2 = _
    rw [show get s33 11 = get s32 11 from rfl,regs32,show get s31 11 = _ from len,
      show get s33 15 = addr ((i+1)*8) from rfl]
    rw [compareNE (by have := recordBound he k;have := width a;omega) (recordBound he k)]
    apply decide_eq_decide.mpr;have := width a;omega
  have step34 := single ha.1 H34.mem.loaded H34.running H34.pc (by unfold lengthOf;decide)
    (.bCond .NE (-24)) rfl rfl rfl (condBranch e.prog s34 _ (-24) _ cond34) (Event.mk.injEq .. |>.mpr ⟨H34.pc,H34.sp,rfl,rfl⟩)
  refine thenRun step28 (thenRun step29 (thenRun step30 (thenRun step31 (thenRun step32 (thenRun step33 (thenRun step34 (?_)))))))
  have c' : Copied m s34.mem.read8 a (i+1) := c.push he ok hi (payload m a lo) w31
  have e0 : get s34 0 = addr a.event := (regs32 0).trans event
  have o : get s34 2 = addr a.out := (regs32 2).trans out
  have f : get s34 3 = addr a.flag := (regs32 3).trans flag
  have u : get s34 13 = addr a.used := (regs32 13).trans used
  have l : get s34 11 = addr (record a) := (regs32 11).trans len
  have st : get s34 14 = addr (dst a) := (regs32 14).trans start
  cases n with
  | zero =>
    have stop : i+1 = words a := sum
    rw [decide_eq_false (by omega : ¬i+1 < words a)]
    rw [stop] at c'
    exact publishSize (i := i+1) ha he yes ok _ H34.follow c' o f u l
  | succ r =>
    rw [decide_eq_true (by omega : i+1 < words a)]
    have go := ih r (by omega) (i := i+1) (by omega) (by omega)
      (s34.setPC (s34.pc + (-24))) (H34.jump (-24) rfl) c'
    simp only [getPc] at go
    exact go e0 o f u l st rfl

private theorem endpoint (ha : admitted e m a) (he : Entry m a) (yes : Wanted a) (ok : Room a)
    (s23 : State) (H23 : Ready e a 23 s23) (c2 : Copied m s23.mem.read8 a 2)
    (event : get s23 0 = addr a.event) (out : get s23 2 = addr a.out)
    (flag : get s23 3 = addr a.flag) (used : get s23 13 = addr a.used)
    (len : get s23 11 = addr (record a)) (start : get s23 14 = addr (dst a)) :
    Runs e m a s23 (readLog e 23 (a.event+32) :: writeLog e 24 (dest a 2) :: readLog e 25 (a.event+24) :: writeLog e 26 (dest a 3) :: quiet e 27 :: copyLog e a 4 (words a-4)) := by
  have k := yes.1.1
  obtain ⟨step23,H24⟩ := readStep ha (s := s23) H23 9 0 32 (a.event+32) (by decide)
    (by unfold lengthOf;decide) rfl (by rw [show get s23 0 = addr a.event from event,← BitVec.ofNat_add]) (eventCell he 32 (by decide) (by have := bodyRoom he k;omega)).permit
  have read23 : u64At s23.mem.read8 (a.event+32) = u64At m (a.event+32) := by
    exact c2.load he ok (by unfold words;omega) (d := 32) (by have := bodyRoom he k;omega)
  rw [read23] at step23 H24
  let s24 := (put s23 9 (addr (u64At m (a.event+32)))).advancePC
  have W24 : Output a (dest a 2) := destCell he yes ok (by unfold words;omega)
  obtain ⟨s25,step24,H25,w24,regs25⟩ := storeNext ha (s := s24) H24 (r 9) 14 16 (dest a 2)
    (u64At m (a.event+32)) (by unfold lengthOf;decide) rfl (by rw [show get s24 14 = addr (dst a) from start,← BitVec.ofNat_add];rfl) (rfl) (SeenSize.u64At_lt _ _) W24.fit W24.allow
  have c3 : Copied m s25.mem.read8 a 3 := c2.push he ok (by unfold words;omega) (port m a) w24
  obtain ⟨step25,H26⟩ := readStep ha (s := s25) H25 9 0 24 (a.event+24) (by decide)
    (by unfold lengthOf;decide) rfl (by rw [show get s25 0 = addr a.event from ((regs25 0).trans event),← BitVec.ofNat_add]) (eventCell he 24 (by decide) (by have := bodyRoom he k;omega)).permit
  have read25 : u64At s25.mem.read8 (a.event+24) = u64At m (a.event+24) := by
    exact c3.load he ok (by unfold words;omega) (d := 24) (by have := bodyRoom he k;omega)
  rw [read25] at step25 H26
  let s26 := (put s25 9 (addr (u64At m (a.event+24)))).advancePC
  have W26 : Output a (dest a 3) := destCell he yes ok (by unfold words;omega)
  obtain ⟨s27,step26,H27,w26,regs27⟩ := storeNext ha (s := s26) H26 (r 9) 14 24 (dest a 3)
    (u64At m (a.event+24)) (by unfold lengthOf;decide) rfl (by rw [show get s26 14 = addr (dst a) from ((regs25 14).trans start),← BitVec.ofNat_add];rfl) (rfl) (SeenSize.u64At_lt _ _) W26.fit W26.allow
  have c4 : Copied m s27.mem.read8 a 4 := c3.push he ok (by unfold words;omega) (family m a) w26
  let s28 := (put s27 15 (addr (4*8))).advancePC
  obtain ⟨step27,H28⟩ := logicalStep ha (s := s27) H27 15 (addr (4*8))
    (by decide) (by unfold lengthOf;decide) (movZ 15 32) rfl (by
      rw [movZStep];rfl)
    (Event.mk.injEq .. |>.mpr ⟨H27.pc,H27.sp,rfl,rfl⟩) rfl rfl
  have event28 : get s28 0 = addr a.event := (regs27 0).trans ((regs25 0).trans (event))
  have out28 : get s28 2 = addr a.out := (regs27 2).trans ((regs25 2).trans (out))
  have flag28 : get s28 3 = addr a.flag := (regs27 3).trans ((regs25 3).trans (flag))
  have used28 : get s28 13 = addr a.used := (regs27 13).trans ((regs25 13).trans (used))
  have len28 : get s28 11 = addr (record a) := (regs27 11).trans ((regs25 11).trans (len))
  have start28 : get s28 14 = addr (dst a) := (regs27 14).trans ((regs25 14).trans (start))
  refine thenRun step23 (thenRun step24 (thenRun step25 (thenRun step26 (thenRun step27 (?_)))))
  rw [show words a-4 = words a-5+1 by unfold words;omega]
  exact copy ha he yes ok (words a-5) (i := 4) (by unfold words;omega) (by decide)
    s28 H28 c4 event28 out28 flag28 used28 len28 start28 rfl

private theorem appendEvent (ha : admitted e m a) (he : Entry m a) (yes : Wanted a) (ok : Room a)
    (s18 : State) (H18 : Ready e a 18 s18) (mem : s18.mem.read8 = m)
    (event : get s18 0 = addr a.event) (out : get s18 2 = addr a.out)
    (flag : get s18 3 = addr a.flag) (used : get s18 13 = addr a.used)
    (len : get s18 11 = addr (record a)) :
    Runs e m a s18 (appendLog e a) := by
  have k := yes.1.1
  have c0 : Copied m s18.mem.read8 a 0 := by rw [mem];exact AppDvDatagram.empty m a
  let s19 := (put s18 14 (addr (a.out+a.used))).advancePC
  obtain ⟨step18,H19⟩ := logicalStep ha (s := s18) H18 14 (addr (a.out+a.used))
    (by decide) (by unfold lengthOf;decide) (regOp .ADD (r 14) (r 2) (r 13)) rfl (by
      rw [addRegStep,out,used,← BitVec.ofNat_add])
    (Event.mk.injEq .. |>.mpr ⟨H18.pc,H18.sp,rfl,rfl⟩) rfl rfl
  let s20 := (put s19 14 (addr (dst a))).advancePC
  obtain ⟨step19,H20⟩ := logicalStep ha (s := s19) H19 14 (addr (dst a))
    (by decide) (by unfold lengthOf;decide) (immOp .ADD 14 14 24) rfl (by
      rw [immAdd,show get s19 14 = addr (a.out+a.used) from rfl,show (24 : BitVec 12).zeroExtend 64 = addr 24 from rfl,← BitVec.ofNat_add];rfl)
    (Event.mk.injEq .. |>.mpr ⟨H19.pc,H19.sp,rfl,rfl⟩) rfl rfl
  have W20 : Output a (dest a 0) := destCell he yes ok (by unfold words;omega)
  obtain ⟨s21,step20,H21,w20,regs21⟩ := storeNext ha (s := s20) H20 (r 11) 14 0 (dest a 0)
    (record a) (by unfold lengthOf;decide) rfl (by rw [show get s20 14 = addr (dst a) from rfl,← BitVec.ofNat_add];rfl) (len) (recordBound he k) W20.fit W20.allow
  have c1 : Copied m s21.mem.read8 a 1 := c0.push he ok (by unfold words;omega) rfl w20
  let s22 := (put s21 9 (addr 1)).advancePC
  obtain ⟨step21,H22⟩ := logicalStep ha (s := s21) H21 9 (addr 1)
    (by decide) (by unfold lengthOf;decide) (movZ 9 1) rfl (by
      rw [movZStep];rfl)
    (Event.mk.injEq .. |>.mpr ⟨H21.pc,H21.sp,rfl,rfl⟩) rfl rfl
  have W22 : Output a (dest a 1) := destCell he yes ok (by unfold words;omega)
  obtain ⟨s23,step22,H23,w22,regs23⟩ := storeNext ha (s := s22) H22 (r 9) 14 8 (dest a 1)
    (1) (by unfold lengthOf;decide) rfl (by rw [show get s22 14 = get s21 14 from rfl,regs21,show get s20 14 = addr (dst a) from rfl,← BitVec.ofNat_add];rfl) (rfl) (by decide) W22.fit W22.allow
  have c2 : Copied m s23.mem.read8 a 2 := c1.push he ok (by unfold words;omega) rfl w22
  have event23 : get s23 0 = addr a.event := (regs23 0).trans ((regs21 0).trans (event))
  have out23 : get s23 2 = addr a.out := (regs23 2).trans ((regs21 2).trans (out))
  have flag23 : get s23 3 = addr a.flag := (regs23 3).trans ((regs21 3).trans (flag))
  have used23 : get s23 13 = addr a.used := (regs23 13).trans ((regs21 13).trans (used))
  have len23 : get s23 11 = addr (record a) := (regs23 11).trans ((regs21 11).trans (len))
  have start23 : get s23 14 = addr (dst a) := (regs23 14).trans ((regs21 14).trans (rfl))
  exact thenRun step18 (thenRun step19 (thenRun step20 (thenRun step21 (thenRun step22 (endpoint ha he yes ok s23 H23 c2 event23 out23 flag23 used23 len23 start23)))))

private theorem checkRoom (ha : admitted e m a) (he : Entry m a) (yes : Wanted a)
    (s10 : State) (H10 : Ready e a 10 s10) (mem : s10.mem.read8 = m)
    (ev : get s10 0 = addr a.event)
    (out : get s10 2 = addr a.out) (flag : get s10 3 = addr a.flag) :
    Runs e m a s10 (roomLog e a) := by
  have k := yes.1.1
  obtain ⟨step10,H11⟩ := readStep ha (s := s10) H10 11 0 0 (a.event+0) (by decide)
    (by unfold lengthOf;decide) rfl (by rw [show get s10 0 = _ from ev,← BitVec.ofNat_add] <;> rfl) (eventCell he 0 (by decide) (by have := he.extent;omega)).permit
  have read10 : u64At s10.mem.read8 (a.event+0) = a.bytes := by
    change u64At s10.mem.read8 _ = _;rw [mem];exact he.bytesEq
  rw [read10] at step10 H11
  let s11 := (put s10 11 (addr (a.bytes))).advancePC
  let s12 := (put s11 11 (addr (record a))).advancePC
  obtain ⟨step11,H12⟩ := logicalStep ha (s := s11) H11 11 (addr (record a))
    (by decide) (by unfold lengthOf;decide) (immOp .SUB 11 11 8) rfl (by
      rw [immSub,show get s11 11 = addr a.bytes from rfl,show (8 : BitVec 12).zeroExtend 64 = 8#64 from rfl,sizeEq he k])
    (Event.mk.injEq .. |>.mpr ⟨H11.pc,H11.sp,rfl,rfl⟩) rfl rfl
  obtain ⟨step12,H13⟩ := readStep ha (s := s12) H12 13 2 16 (a.out+16) (by decide)
    (by unfold lengthOf;decide) rfl (by rw [show get s12 2 = _ from out,← BitVec.ofNat_add] <;> rfl) (header he 16 (by decide)).permit
  have read12 : u64At s12.mem.read8 (a.out+16) = a.used := by
    change u64At s10.mem.read8 _ = _;rw [mem];exact he.usedEq
  rw [read12] at step12 H13
  let s13 := (put s12 13 (addr (a.used))).advancePC
  obtain ⟨step13,H14⟩ := readStep ha (s := s13) H13 9 2 0 (a.out+0) (by decide)
    (by unfold lengthOf;decide) rfl (by rw [show get s13 2 = _ from out,← BitVec.ofNat_add] <;> rfl) (header he 0 (by decide)).permit
  have read13 : u64At s13.mem.read8 (a.out+0) = a.capacity := by
    change u64At s10.mem.read8 _ = _;rw [mem];exact he.capacityEq
  rw [read13] at step13 H14
  let s14 := (put s13 9 (addr (a.capacity))).advancePC
  let s15 := (put s14 9 (addr a.capacity - 24#64)).advancePC
  obtain ⟨step14,H15⟩ := logicalStep ha (s := s14) H14 9 (addr a.capacity - 24#64)
    (by decide) (by unfold lengthOf;decide) (immOp .SUB 9 9 24) rfl (by
      rw [immSub];rfl)
    (Event.mk.injEq .. |>.mpr ⟨H14.pc,H14.sp,rfl,rfl⟩) rfl rfl
  let s16 := (put s15 9 (addr (a.capacity-24-a.used))).advancePC
  obtain ⟨step15,H16⟩ := logicalStep ha (s := s15) H15 9 (addr (a.capacity-24-a.used))
    (by decide) (by unfold lengthOf;decide) (regOp .SUB (r 9) (r 9) (r 13)) rfl (by
      rw [subRegStep,show get s15 9 = addr a.capacity - 24#64 from rfl,show get s15 13 = addr a.used from rfl,freeEq he])
    (Event.mk.injEq .. |>.mpr ⟨H15.pc,H15.sp,rfl,rfl⟩) rfl rfl
  let s17 := (s16.setPState (AddWithCarry64 (get s16 9) (~~~(get s16 11)) true).2).advancePC
  have H17 := H16.flags (AddWithCarry64 (get s16 9) (~~~(get s16 11)) true).2
  have step16 : Fragment e s16 s17 (quiet e 16) :=
    single ha.1 H16.mem.loaded H16.running H16.pc (by unfold lengthOf;decide)
    (regOp .SUBS .xzr (r 9) (r 11)) rfl rfl rfl (cmpStep _ _ _ _) (Event.mk.injEq .. |>.mpr ⟨H16.pc,H16.sp,rfl,rfl⟩)
  have cond17 : ConditionHolds .CC s17.pstate = decide (¬Room a) := by
    change ConditionHolds _ (AddWithCarry64 (get s16 9) (~~~(get s16 11)) true).2 = _
    change (!(AddWithCarry64 (addr (a.capacity-24-a.used)) (~~~(addr (record a))) true).2.c) = _
    rw [subC]
    apply Bool.eq_iff_iff.mpr
    simp only [Bool.not_eq_true',decide_eq_false_iff_not,decide_eq_true_eq,Nat.not_le,shortEq he k]
  have step17 := single ha.1 H17.mem.loaded H17.running H17.pc (by unfold lengthOf;decide)
    (.bCond .CC 112) rfl rfl rfl (condBranch e.prog s17 _ 112 _ cond17) (Event.mk.injEq .. |>.mpr ⟨H17.pc,H17.sp,rfl,rfl⟩)
  refine thenRun step10 (thenRun step11 (thenRun step12 (thenRun step13 (thenRun step14 (thenRun step15 (thenRun step16 (thenRun step17 (?_))))))))
  by_cases bad : ¬Room a
  · rw [ite_eq_left bad,decide_eq_true bad]
    exact finish45 ha _ (H17.jump 112 rfl) (show Post m a 1 s10.mem.read8 by rw [mem];exact reject m a yes bad)
  rw [ite_eq_right bad,decide_eq_false bad]
  exact appendEvent ha he yes (Classical.byContradiction bad) _ H17.follow mem ev out flag rfl rfl

private theorem checkSize (ha : admitted e m a) (he : Entry m a) (route : Routed a)
    (s7 : State) (H7 : Ready e a 7 s7) (mem : s7.mem.read8 = m)
    (ev : get s7 0 = addr a.event)
    (out : get s7 2 = addr a.out) (flag : get s7 3 = addr a.flag) :
    Runs e m a s7 (sizeLog e a) := by
  have k := route.1
  obtain ⟨step7,H8⟩ := readStep ha (s := s7) H7 9 0 56 (a.event+56) (by decide)
    (by unfold lengthOf;decide) rfl (by rw [show get s7 0 = _ from ev,← BitVec.ofNat_add] <;> rfl) (eventCell he 56 (by decide) (bodyRoom he k)).permit
  have read7 : u64At s7.mem.read8 (a.event+56) = a.size := by
    change u64At s7.mem.read8 _ = _;rw [mem];exact (he.datagram k).2.1
  rw [read7] at step7 H8
  let s8 := (put s7 9 (addr (a.size))).advancePC
  let s9 := (s8.setPState (AddWithCarry64 (get s8 9) (~~~(1280 : BitVec 64)) true).2).advancePC
  have H9 := H8.flags (AddWithCarry64 (get s8 9) (~~~(1280 : BitVec 64)) true).2
  have step8 : Fragment e s8 s9 (quiet e 8) :=
    single ha.1 H8.mem.loaded H8.running H8.pc (by unfold lengthOf;decide)
    (.addSubImm .W64 .SUBS .xzr (r 9) 1280 false) rfl rfl rfl (kindCmp _ _ _) (Event.mk.injEq .. |>.mpr ⟨H8.pc,H8.sp,rfl,rfl⟩)
  have cond9 : ConditionHolds .HI s9.pstate = decide (1280 < a.size) := by
    change ConditionHolds _ (AddWithCarry64 (get s8 9) (~~~(1280 : BitVec 64)) true).2 = _
    rw [condHI,show get s8 9 = addr a.size from rfl,BitVec.toNat_ofNat,Nat.mod_eq_of_lt (countBound he k)];rfl
  have step9 := single ha.1 H9.mem.loaded H9.running H9.pc (by unfold lengthOf;decide)
    (.bCond .HI 112) rfl rfl rfl (condBranch e.prog s9 _ 112 _ cond9) (Event.mk.injEq .. |>.mpr ⟨H9.pc,H9.sp,rfl,rfl⟩)
  refine thenRun step7 (thenRun step8 (thenRun step9 (?_)))
  by_cases large : 1280 < a.size
  · rw [ite_eq_left large,decide_eq_true large]
    apply consume ha he _ (H9.jump 112 rfl) flag
    intro f w;apply dropped route large;rw [← mem];exact w
  rw [ite_eq_right large,decide_eq_false large]
  exact checkRoom ha he ⟨route,Nat.le_of_not_lt large⟩ _ H9.follow mem ev out flag

private theorem checkSocket (ha : admitted e m a) (he : Entry m a) (k : a.kind = 24)
    (s3 : State) (H3 : Ready e a 3 s3) (mem : s3.mem.read8 = m)
    (ev : get s3 0 = addr a.event) (socket : get s3 1 = addr a.socket)
    (out : get s3 2 = addr a.out) (flag : get s3 3 = addr a.flag) :
    Runs e m a s3 (socketLog e a) := by
  obtain ⟨step3,H4⟩ := readStep ha (s := s3) H3 9 0 16 (a.event+16) (by decide)
    (by unfold lengthOf;decide) rfl (by rw [show get s3 0 = _ from ev,← BitVec.ofNat_add] <;> rfl) (eventCell he 16 (by decide) (by have := bodyRoom he k;omega)).permit
  have read3 : u64At s3.mem.read8 (a.event+16) = a.source := by
    change u64At s3.mem.read8 _ = _;rw [mem];exact (he.datagram k).1
  rw [read3] at step3 H4
  let s4 := (put s3 9 (addr (a.source))).advancePC
  obtain ⟨step4,H5⟩ := readStep ha (s := s4) H4 10 1 0 (a.socket) (by decide)
    (by unfold lengthOf;decide) rfl (by rw [show get s4 1 = _ from socket,← BitVec.ofNat_add] <;> rfl) (socketCell he).permit
  have read4 : u64At s4.mem.read8 (a.socket) = a.target := by
    change u64At s3.mem.read8 _ = _;rw [mem];exact he.targetEq
  rw [read4] at step4 H5
  let s5 := (put s4 10 (addr (a.target))).advancePC
  let s6 := (s5.setPState (AddWithCarry64 (get s5 9) (~~~(get s5 10)) true).2).advancePC
  have H6 := H5.flags (AddWithCarry64 (get s5 9) (~~~(get s5 10)) true).2
  have step5 : Fragment e s5 s6 (quiet e 5) :=
    single ha.1 H5.mem.loaded H5.running H5.pc (by unfold lengthOf;decide)
    (regOp .SUBS .xzr (r 9) (r 10)) rfl rfl rfl (cmpStep _ _ _ _) (Event.mk.injEq .. |>.mpr ⟨H5.pc,H5.sp,rfl,rfl⟩)
  have cond6 : ConditionHolds .NE s6.pstate = decide (a.source ≠ a.target) := by
    change ConditionHolds _ (AddWithCarry64 (get s5 9) (~~~(get s5 10)) true).2 = _
    exact compareNE (x := a.source) (y := a.target) ((he.datagram k).1 ▸ SeenSize.u64At_lt m _)
      (he.targetEq ▸ SeenSize.u64At_lt m _)
  have step6 := single ha.1 H6.mem.loaded H6.running H6.pc (by unfold lengthOf;decide)
    (.bCond .NE 140) rfl rfl rfl (condBranch e.prog s6 _ 140 _ cond6) (Event.mk.injEq .. |>.mpr ⟨H6.pc,H6.sp,rfl,rfl⟩)
  refine thenRun step3 (thenRun step4 (thenRun step5 (thenRun step6 (?_))))
  by_cases no : a.source ≠ a.target
  · rw [ite_eq_left no,decide_eq_true no]
    apply ignoreEvent ha he _ (H6.jump 140 rfl) flag
    intro f w;apply skipped (fun h => no h.2);rw [← mem];exact w
  rw [ite_eq_right no,decide_eq_false no]
  exact checkSize ha he ⟨k,Classical.byContradiction no⟩ _ H6.follow mem ev out flag

theorem execution (e : Env) (m : Lantern.Reference.Memory) (a : Args)
    (he : Entry m a) (ha : admitted e m a) : Runs e m a e.state (footprint e a) := by
  let s0 := e.state
  have mem : s0.mem.read8 = m := funext ha.2.memory
  have v0 : get s0 0 = addr a.event := ha.2.argRegs 0 (by simp [argsList])
  have v1 : get s0 1 = addr a.socket := ha.2.argRegs 1 (by simp [argsList])
  have out : get s0 2 = addr a.out := ha.2.argRegs 2 (by simp [argsList])
  have flag : get s0 3 = addr a.flag := ha.2.argRegs 3 (by simp [argsList])
  have H0 : Ready e a 0 s0 := by
    refine ⟨?_,ha.2.running,⟨ha.2.loaded,fun _ => rfl,fun _ h => h⟩,rfl,rfl,fun _ _ _ => rfl⟩
    unfold s0 pcAt;rw [ha.2.pc,ha.1.offset]

  obtain ⟨step0,H1⟩ := readStep ha (s := s0) H0 9 0 8 (a.event+8) (by decide)
    (by unfold lengthOf;decide) rfl (by rw [show get s0 0 = _ from v0,← BitVec.ofNat_add] <;> rfl) (eventCell he 8 (by decide) he.extent).permit
  have read0 : u64At s0.mem.read8 (a.event+8) = a.kind := by
    change u64At s0.mem.read8 _ = _;rw [mem];exact he.kindEq
  rw [read0] at step0 H1
  let s1 := (put s0 9 (addr (a.kind))).advancePC
  let s2 := (s1.setPState (AddWithCarry64 (get s1 9) (~~~(24 : BitVec 64)) true).2).advancePC
  have H2 := H1.flags (AddWithCarry64 (get s1 9) (~~~(24 : BitVec 64)) true).2
  have step1 : Fragment e s1 s2 (quiet e 1) :=
    single ha.1 H1.mem.loaded H1.running H1.pc (by unfold lengthOf;decide)
    (.addSubImm .W64 .SUBS .xzr (r 9) 24 false) rfl rfl rfl (kindCmp _ _ _) (Event.mk.injEq .. |>.mpr ⟨H1.pc,H1.sp,rfl,rfl⟩)
  have cond2 : ConditionHolds .NE s2.pstate = decide (a.kind ≠ 24) := by
    change ConditionHolds _ (AddWithCarry64 (get s1 9) (~~~(24 : BitVec 64)) true).2 = _
    exact compareNE (x := a.kind) (y := 24) (he.kindEq ▸ SeenSize.u64At_lt m _) (by decide)
  have step2 := single ha.1 H2.mem.loaded H2.running H2.pc (by unfold lengthOf;decide)
    (.bCond .NE 156) rfl rfl rfl (condBranch e.prog s2 _ 156 _ cond2) (Event.mk.injEq .. |>.mpr ⟨H2.pc,H2.sp,rfl,rfl⟩)
  refine thenRun step0 (thenRun step1 (thenRun step2 (?_)))
  by_cases no : a.kind ≠ 24
  · rw [ite_eq_left no,decide_eq_true no]
    apply ignoreEvent ha he _ (H2.jump 156 rfl) flag
    intro f w;apply skipped (fun h => no h.1);rw [← mem];exact w
  rw [ite_eq_right no,decide_eq_false no]
  exact checkSocket ha he (Classical.byContradiction no) _ H2.follow mem v0 v1 out flag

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
  generalize footprint e a = l at hs runOK
  obtain ⟨t,walk,retOk,out,frame⟩ := runOK
  refine ⟨⟨t, project e t l, l, walk, rfl⟩, ?_⟩
  intro f run ex
  obtain ⟨trace, hw, rfl⟩ := ex
  obtain ⟨rfl,rfl⟩ := DWalk.unique hw walk
  refine ⟨⟨out, fun q hq => Or.inl (access (e := e) he hs true q hq),
    fun q hq => Or.inl (access (e := e) he hs false q hq), fun q hq _ _ => frame q hq,
    fun hn q _ => rollback (a := a) out hn q, fun _ => rfl, ?_, ?_, hs.steps, rfl⟩, retOk.1⟩
  · intro c hc
    change c ∈ calls e trace at hc
    rw [hs.silent] at hc
    exact (List.not_mem_nil hc).elim
  · exact Nat.le_of_eq (stackUse_eq_zero_of_sp e _ hs.sp)


theorem publicTrace : contract.PublicTrace (machine) := by
  intro e₁ e₂ m₁ m₂ a f₁ f₂ run₁ run₂ he₁ he₂ ha₁ ha₂ hp _hm ex₁ ex₂
  obtain ⟨_, hw₁, _⟩ := execution e₁ m₁ a he₁ ha₁
  obtain ⟨_, hw₂, _⟩ := execution e₂ m₂ a he₂ ha₂
  obtain ⟨t₁, hx₁, rfl⟩ := ex₁
  obtain ⟨t₂, hx₂, rfl⟩ := ex₂
  rw [(DWalk.unique hx₁ hw₁).2, (DWalk.unique hx₂ hw₂).2]

  have same := sameLog (a := a) hp
  have hs := (safety e₁ m₁ a he₁).silent
  have ht := (safety e₂ m₂ a he₂).silent
  generalize footprint e₁ a = l at hs same ⊢
  generalize footprint e₂ a = t at ht same ⊢
  have hd (w : Bool) : dataBytes e₁ w l = dataBytes e₂ w t := by
    simp only [same,dataBytes,stack,image,hp.1,hp.2.1,hp.2.2.2.1,hp.2.2.2.2.2.1]
  exact ⟨hd false,hd true,hs.trans ht.symm,
    rfl,congrArg List.length same⟩

def controlExecution (e : Env) (f : State) (pcs : List Lantern.Reference.Address) : Prop :=
  ∃ trace, DWalk e.prog e.mkEvent 0 e.state f trace ∧ pcs = trace.map Event.pc

abbrev ControlTrace := Lantern.Reference.AppDvDatagram.ControlTrace machine controlExecution

theorem controlTrace : ControlTrace := by
  intro e₁ e₂ m₁ m₂ a f₁ f₂ pcs₁ pcs₂ he₁ he₂ ha₁ ha₂ hp _hm ex₁ ex₂
  obtain ⟨_, hw₁, _⟩ := execution e₁ m₁ a he₁ ha₁
  obtain ⟨_, hw₂, _⟩ := execution e₂ m₂ a he₂ ha₂
  obtain ⟨t₁, hx₁, rfl⟩ := ex₁
  obtain ⟨t₂, hx₂, rfl⟩ := ex₂
  rw [(DWalk.unique hx₁ hw₁).2, (DWalk.unique hx₂ hw₂).2]
  exact congrArg (List.map Event.pc) (sameLog (a := a) hp)

private def sampleArgs : Args :=
  ⟨.minimal,0x2000000,0x2000010,0x2011000,0x2011018,16,0,0,0,0,24,0⟩
private def sampleBase : Lantern.Reference.Address := 0x37b040
private def sampleProg : Program := .ofWords sampleBase (instWords .minimal).toList
private def sampleData (p : Lantern.Reference.Address) : BitVec 8 :=
  if p = 0x2000000 then 16 else if p = 0x2011000 then 24 else 0
private def sampleMem : Arm64.Memory := {
  cells := fun p => if sampleBase.toNat ≤ p.toNat ∧ p.toNat < sampleBase.toNat + 188 then
    some (some Perm.rx, (sampleProg).code[(p - sampleBase).toNat]!)
    else some (some Perm.rw, sampleData p)
}
private def sampleEnv : Env := {
  state := {
    pc := sampleBase
    sp := 0x3000000
    regs := (((RegFile.empty.write 0 (addr sampleArgs.event)).write 1 (addr sampleArgs.socket)).write 2 (addr sampleArgs.out)).write 3 (addr sampleArgs.flag)
    mem := (sampleMem)
    status := .Running
  }
  prog := (sampleProg)
  base := sampleBase
  textBytes := 188
  calleeName := fun _ => ""
  mkEvent := event
  stackBytes := 0
  entryOffset := 0
}

private theorem sampleLoaded : (sampleProg).CodeLoaded (sampleMem) := by
  unfold Program.CodeLoaded
  refine ⟨by decide, by decide, ?_⟩
  intro i hi
  change i < 188 at hi
  have hp : (sampleBase + addr i).toNat = 0x37b040 + i := by
    rw [BitVec.toNat_add, BitVec.toNat_ofNat, show sampleBase.toNat = 0x37b040 from rfl,
      Nat.mod_eq_of_lt (by omega : i < 2 ^ 64), Nat.mod_eq_of_lt (by omega)]
  have hi' : (sampleBase + addr i - sampleBase).toNat = i := by
    rw [show sampleBase + addr i - sampleBase = addr i by bv_omega]
    rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]
  have hc : (sampleMem).cells (sampleBase + addr i) = some (some Perm.rx, (sampleProg).code[i]) := by
    simp only [sampleMem, hp, show sampleBase.toNat = 0x37b040 from rfl, hi']
    rw [ite_eq_left (by omega : 0x37b040 ≤ 0x37b040 + i ∧ 0x37b040 + i < 0x37b040 + 188),
      getElem!_pos (sampleProg).code i hi]
  change (sampleMem).read8 (sampleBase + addr i) = _ ∧ (sampleMem).perm (sampleBase + addr i) = some Perm.rx ∧
    (sampleMem).isLazyFree (sampleBase + addr i) = false
  simp [Arm64.Memory.read8, Arm64.Memory.perm, Arm64.Memory.isLazyFree, hc] <;> exact ⟨rfl, rfl⟩

private theorem samplePerm (q : Lantern.Reference.Address) (hq : 0x37b040 + 188 ≤ q.toNat) :
    (sampleMem).canRead q 1 = true ∧ (sampleMem).canWrite q 1 = true := by
  have hc : (sampleMem).cells q = some (some Perm.rw, sampleData q) := by
    change (if 0x37b040 ≤ q.toNat ∧ q.toNat < 0x37b040 + 188 then _ else _) = _
    rw [ite_eq_right (by omega : ¬(0x37b040 ≤ q.toNat ∧ q.toNat < 0x37b040 + 188))]
  simp only [Arm64.Memory.canRead, Arm64.Memory.canWrite, Arm64.Memory.allPerm, Arm64.Memory.allNoLazyFree,
    Arm64.Memory.perm, Arm64.Memory.isLazyFree, hc]
  exact ⟨rfl, rfl⟩

theorem nonVacuity : ∃ e m a, contract.entry m a ∧ (machine).admissible e m a := by
  have ent : Entry (sampleMem).read8 sampleArgs := by
    constructor
    all_goals first
      | (unfold Fits; decide)
      | (unfold Apart; decide)
      | (intro h;change 0 = 24 at h;omega)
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
      have hw : Within 0x2011018 8 q := hq.elim id (fun h => by have := h.1.1.1;change 0 = 24 at this;omega)
      unfold Within at hw
      change 0x37b040 ≤ q.toNat ∧ q.toNat < 0x37b040 + 188 at h
      omega
    · intro q hq
      change 0x3000000 - 0 ≤ q.toNat ∧ q.toNat < 0x3000000 at hq
      omega
    · intro q hq
      change Within 0x2000000 16 q ∨ Within 0x2000010 8 q ∨ Within 0x2011000 24 q at hq
      unfold Within at hq
      exact ((samplePerm) q (by omega)).1
    · intro q hq
      change Writable sampleArgs q at hq
      have hw : Within 0x2011018 8 q := hq.elim id (fun h => by have := h.1.1.1;change 0 = 24 at this;omega)
      unfold Within at hw
      exact (samplePerm) q (by omega)

end Lantern.Proofs.ARM64.lantern_app_dv_datagram

namespace Lantern.ARM64.lantern_app_dv_datagram

abbrev machine := Lantern.Proofs.ARM64.lantern_app_dv_datagram.machine
abbrev stepBound := Lantern.Proofs.ARM64.lantern_app_dv_datagram.stepBound

theorem equal : Lantern.Reference.AppDvDatagram.spec.Equal .arm64 stepBound machine :=
  Lantern.Proofs.ARM64.lantern_app_dv_datagram.equal

theorem publicTrace : Lantern.Reference.AppDvDatagram.spec.PublicTrace machine :=
  Lantern.Proofs.ARM64.lantern_app_dv_datagram.publicTrace

theorem nonVacuity : ∃ e m a, Lantern.Reference.AppDvDatagram.spec.entry m a ∧ machine.admissible e m a :=
  Lantern.Proofs.ARM64.lantern_app_dv_datagram.nonVacuity

theorem controlTrace : Lantern.Proofs.ARM64.lantern_app_dv_datagram.ControlTrace :=
  Lantern.Proofs.ARM64.lantern_app_dv_datagram.controlTrace

end Lantern.ARM64.lantern_app_dv_datagram
