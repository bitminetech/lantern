import LanternProofs.ARM64.lantern_node_size.Steps
import LanternReference.EpochReset
import LanternProofs.ARM64.lantern_seen_size.TailOps
import LanternProofs.ARM64.lantern_store_size.Execution
import LanternReference.GetMaxPayloadGasLimit
import LanternProofs.SigFind
import LanternModels.ARM64.lantern_sig_findImage
import LanternProofs.ARM64.lantern_app_store_slot.Loop

namespace Lantern.Proofs.ARM64.lantern_sig_find

open Lantern.Proofs.SeenSize (addr_exact)
open Lantern.Proofs.SigFind
open Lantern.Reference.EpochReset (Write)
open Lantern.Proofs.ARM64.lantern_seen_size (lsr lsl add adds cbnz)
open Arm64 Lantern.Contract Lantern.Models Lantern.Models.ARM64
open Lantern.Reference Lantern.Reference.SigFind
open Lantern.Proofs.ARM64.Contract Lantern.Proofs.ARM64.Helpers Lantern.Proofs.ARM64.Helpers.Mem
open Lantern.Proofs.ARM64.lantern_app_store_slot
  (r get put load movZ regOp retInst event loadStep movZStep immOp subResult cmpStep subC subZ addRegStep subRegStep retStep
    getPutSame getPutOther getNext getPc pcAt advancePcAt pcForward)

set_option linter.unusedSimpArgs false
set_option maxHeartbeats 3800000
set_option maxRecDepth 6144

private abbrev contract := spec

abbrev stepBound (_ : Lantern.Reference.Memory) (a : Args) := 8*(SigFind.bytes a.rows+3)
abbrev Shape := Preset
abbrev shape (a : Args) := a.preset
def instWords : Shape → Array (BitVec 32)
  | .mainnet => lantern_sig_find.words0
  | .minimal => lantern_sig_find.words0
def lengthOf (_ : Shape) := 34

private abbrev field (dst base : Nat) (off : BitVec 64) : Instr :=
  .ldr .W64 .X64 false (r dst) (.Offset (r base) off)

private abbrev publish (src : Reg) (base : Nat) (off : BitVec 64) : Instr :=
  .str .X64 src (.Offset (r base) off)

def instruction (_p : Shape) : Nat → Instr
  | 0 => field 3 0 0
  | 1 => immOp .ADD 0 0 16
  | 2 => .cbz .W64 false (r 3) 112
  | 3 => field 4 0 8
  | 4 => movZ 5 48
  | 5 => .dataProc3 .W64 .MADD (r 5) (r 4) (r 5) .xzr
  | 6 => immOp .ADD 5 5 128
  | 7 => field 6 1 0
  | 8 => regOp .SUBS .xzr (r 4) (r 6)
  | 9 => .bCond .NE 68
  | 10 => field 7 0 0
  | 11 => .addSubImm .W64 .SUBS .xzr (r 7) 1 false
  | 12 => .bCond .HI 56
  | 13 => movZ 8 0
  | 14 => regOp .ADD (r 9) (r 0) (r 8)
  | 15 => field 9 9 40
  | 16 => regOp .ADD (r 10) (r 1) (r 8)
  | 17 => field 10 10 8
  | 18 => regOp .SUBS .xzr (r 9) (r 10)
  | 19 => .bCond .NE 28
  | 20 => immOp .ADD 8 8 8
  | 21 => regOp .SUBS .xzr (r 8) (r 5)
  | 22 => .bCond .CC (-32)
  | 23 => publish (r 7) 2 0
  | 24 => movZ 0 0
  | 25 => retInst
  | 26 => immOp .ADD 5 5 40
  | 27 => regOp .ADD (r 0) (r 0) (r 5)
  | 28 => regOp .SUB (r 3) (r 3) (r 5)
  | 29 => .b (-108)
  | 30 => .moveWide .W64 .MOVN (r 7) 0 0
  | 31 => publish (r 7) 2 0
  | 32 => movZ 0 0
  | 33 => retInst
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

private theorem finish24 {e : Env} {a : Args} {m : Lantern.Reference.Memory}
    (ha : admitted e m a) (b : State) (h : Ready e a 24 b)
    (ok : Post m a 0 b.mem.read8) : Runs e m a b [quiet e 24, quiet e 25] := by
  have pc := h.pc
  have loaded : e.prog.CodeLoaded b.mem := h.mem.loaded
  let d := (put b 0 0).advancePC
  let f := d.setPC (ret e)
  have pd : d.pc = pcAt e 25 := advancePcAt (s := put b 0 0) pc
  have saved (k : Nat) (lo : 18 ≤ k) (up : k ≤ 30) : get d k = get e.state k := by
    have same : get b k = get b k := rfl
    simp only [d,getNext,getPutOther _ _ _ _ (apartReg lo up (by decide : 0 < 18)),same]
    exact h.saved k lo up
  have last : e.prog.evalInst retInst d = f := by
    rw [retStep,saved 30 (by decide) (by decide)]
    rfl
  have fetched := fetch (s := d) (i := ⟨25,by unfold lengthOf;decide⟩) ha.1 loaded pd
  rw [show instruction (shape a) 25 = retInst by rfl] at fetched
  have done := DWalk.last (s := d) (prog := e.prog) (mkEv := e.mkEvent) h.running
    fetched (by rfl) (by rw [last]; exact h.running)
  have obs : e.mkEvent retInst d = quiet e 25 := by
    rw [ha.1.mkEvent]
    exact Event.mk.injEq .. |>.mpr ⟨pd,h.sp,rfl,rfl⟩
  rw [last,obs] at done

  have third : Fragment e b d (quiet e 24) :=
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
private theorem finish32 {e : Env} {a : Args} {m : Lantern.Reference.Memory}
    (ha : admitted e m a) (b : State) (h : Ready e a 32 b)
    (ok : Post m a 0 b.mem.read8) : Runs e m a b [quiet e 32, quiet e 33] := by
  have pc := h.pc
  have loaded : e.prog.CodeLoaded b.mem := h.mem.loaded
  let d := (put b 0 0).advancePC
  let f := d.setPC (ret e)
  have pd : d.pc = pcAt e 33 := advancePcAt (s := put b 0 0) pc
  have saved (k : Nat) (lo : 18 ≤ k) (up : k ≤ 30) : get d k = get e.state k := by
    have same : get b k = get b k := rfl
    simp only [d,getNext,getPutOther _ _ _ _ (apartReg lo up (by decide : 0 < 18)),same]
    exact h.saved k lo up
  have last : e.prog.evalInst retInst d = f := by
    rw [retStep,saved 30 (by decide) (by decide)]
    rfl
  have fetched := fetch (s := d) (i := ⟨33,by unfold lengthOf;decide⟩) ha.1 loaded pd
  rw [show instruction (shape a) 33 = retInst by rfl] at fetched
  have done := DWalk.last (s := d) (prog := e.prog) (mkEv := e.mkEvent) h.running
    fetched (by rfl) (by rw [last]; exact h.running)
  have obs : e.mkEvent retInst d = quiet e 33 := by
    rw [ha.1.mkEvent]
    exact Event.mk.injEq .. |>.mpr ⟨pd,h.sp,rfl,rfl⟩
  rw [last,obs] at done

  have third : Fragment e b d (quiet e 32) :=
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


private theorem ifZero (p : Program) (s : State) (rd : Nat) (disp : BitVec 64)
    {x : Nat} (value : get s rd = addr x) (bound : x < 2^64) :
    p.evalInst (.cbz .W64 false (r rd) disp) s =
      s.setPC (if decide (x = 0) then s.pc + disp else s.pc + 4) := by
  have h : s.readReg64 (r rd) = addr x := value
  have eq : addr x = 0#64 ↔ x = 0 := natEq _ _ bound (show 0 < 2^64 by decide)
  by_cases hz : x = 0 <;> simp [Program.evalInst,execInstWithSvc,State.readReg,h,eq,hz,State.advancePC,State.setPC]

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
    p.evalInst (.addSubImm .W64 .SUBS .xzr (r 7) v false) s =
      (s.setPState (AddWithCarry64 (get s 7) (~~~(v.zeroExtend 64)) true).2).advancePC := by
  simp [Program.evalInst,execInstWithSvc,evalAddSub,State.readReg,State.writeReg,State.writeReg64]

variable {m : Lantern.Reference.Memory} {a : Args} {e : Env} {i j n : Nat} {tail : List Event}

private theorem condHI (x y : BitVec 64) :
    ConditionHolds .HI (AddWithCarry64 x (~~~y) true).2 = decide (y.toNat < x.toNat) := by
  simp only [ConditionHolds, subC, subZ]
  apply Bool.eq_iff_iff.mpr
  simp
  bv_omega

private def itineraryAux (e : Env) (a : Args) : List Block → List Event
  | [] => []
  | .start :: l =>
    readLog e 0 (a.table) :: quiet e 1 :: itineraryAux e a l
  | .test :: l =>
    quiet e 2 :: itineraryAux e a l
  | .count p :: l =>
    readLog e 3 (p+8) :: quiet e 4 :: quiet e 5 :: quiet e 6 :: readLog e 7 (a.query) :: quiet e 8 :: quiet e 9 :: itineraryAux e a l
  | .valid p :: l =>
    readLog e 10 (p) :: quiet e 11 :: quiet e 12 :: itineraryAux e a l
  | .reset :: l =>
    quiet e 13 :: itineraryAux e a l
  | .pair p i :: l =>
    quiet e 14 :: readLog e 15 (p + i + 40) :: quiet e 16 :: readLog e 17 (a.query + i + 8) :: quiet e 18 :: quiet e 19 :: itineraryAux e a l
  | .bump :: l =>
    quiet e 20 :: quiet e 21 :: quiet e 22 :: itineraryAux e a l
  | .hit :: l =>
    writeLog e 23 (a.out) :: quiet e 24 :: quiet e 25 :: itineraryAux e a l
  | .skip :: l =>
    quiet e 26 :: quiet e 27 :: quiet e 28 :: quiet e 29 :: itineraryAux e a l
  | .miss :: l =>
    quiet e 30 :: writeLog e 31 (a.out) :: quiet e 32 :: quiet e 33 :: itineraryAux e a l
def footprint (e : Env) (a : Args) := itineraryAux e a (plan a)

private theorem boundAux (e : Env) (m : Lantern.Reference.Memory) (a : Args) (he : Entry m a)
    {st : Stage} {l : List Block} (h : Legal m a st l) : Safe e a (itineraryAux e a l) (8*l.length) := by
  have stop : Safe e a [] 0 := ⟨by simp,rfl,by simp,by simp⟩
  induction h with
  | @start l _ ih =>
    exact ((ih.skip 1).io 0 false (a.table) 8 (usedCell he).permit).raise (by simp only [List.length_cons,List.length_nil]; omega)
  | @test p n l bound _ ih =>
    exact (ih.skip 2).raise (by simp only [List.length_cons,List.length_nil]; omega)
  | @count p n k l cell readK _ ih =>
    exact (((((((ih.skip 9).skip 8).io 7 false (a.query) 8 (countCell he).permit).skip 6).skip 5).skip 4).io 3 false (p+8) 8 (cell).permit).raise (by simp only [List.length_cons,List.length_nil]; omega)
  | @valid p n z v l cell readV _ ih =>
    exact (((ih.skip 12).skip 11).io 10 false (p) 8 (cell).permit).raise (by simp only [List.length_cons,List.length_nil]; omega)
  | @reset p n z v l _ ih =>
    exact (ih.skip 13).raise (by simp only [List.length_cons,List.length_nil]; omega)
  | @pair p n z v i x y l left right rx ry _ ih =>
    exact ((((((ih.skip 19).skip 18).io 17 false (a.query + i + 8) 8 (right).permit).skip 16).io 15 false (p + i + 40) 8 (left).permit).skip 14).raise (by simp only [List.length_cons,List.length_nil]; omega)
  | @bump p n z v i l le bound _ ih =>
    exact (((ih.skip 22).skip 21).skip 20).raise (by simp only [List.length_cons,List.length_nil]; omega)
  | @hit v bound ans =>
    exact (((stop.skip 25).skip 24).io 23 true (a.out) 8 (outputCell he).permit).raise (by simp only [List.length_cons,List.length_nil]; omega)
  | @skip p n z l le _ ih =>
    exact ((((ih.skip 29).skip 28).skip 27).skip 26).raise (by simp only [List.length_cons,List.length_nil]; omega)
  | @miss ans =>
    exact ((((stop.skip 33).skip 32).io 31 true (a.out) 8 (outputCell he).permit).skip 30).raise (by simp only [List.length_cons,List.length_nil]; omega)

theorem safety (e : Env) (m : Lantern.Reference.Memory) (a : Args) (he : Entry m a) :
    Safe e a (footprint e a) (stepBound m a) :=
  (boundAux e m a he (legal he).1).raise (Nat.mul_le_mul_left _ (legal he).2)

private theorem sameLog {e₁ e₂ : Env} {a : Args} (hp : SamePublic e₁ e₂) :
    footprint e₁ a = footprint e₂ a := by
  unfold footprint
  induction plan a with
  | nil => rfl
  | cons b l ih => cases b <;> simp only [itineraryAux,ih,readLog,writeLog,quiet,pcAt,hp.1,hp.2.2.2.2.2.1]

section
attribute [local irreducible] u64At SigFind.bytes SigFind.ref
private def Follow (e : Env) (m : Lantern.Reference.Memory) (a : Args) (l : List Block) : Stage → Prop
  | .start =>
    ∀ s0 : State, Ready e a 0 s0 →
    s0.mem.read8 = m →
    get s0 0 = addr a.table →
    get s0 1 = addr a.query →
    get s0 2 = addr a.out →
    Runs e m a s0 (itineraryAux e a l)
  | .test p n =>
    ∀ s2 : State, Ready e a 2 s2 →
    s2.mem.read8 = m →
    get s2 0 = addr p →
    get s2 3 = addr n →
    get s2 1 = addr a.query →
    get s2 2 = addr a.out →
    Runs e m a s2 (itineraryAux e a l)
  | .count p n =>
    ∀ s3 : State, Ready e a 3 s3 →
    s3.mem.read8 = m →
    get s3 0 = addr p →
    get s3 3 = addr n →
    get s3 1 = addr a.query →
    get s3 2 = addr a.out →
    Runs e m a s3 (itineraryAux e a l)
  | .valid p n z =>
    ∀ s10 : State, Ready e a 10 s10 →
    s10.mem.read8 = m →
    get s10 0 = addr p →
    get s10 3 = addr n →
    get s10 5 = addr z →
    get s10 1 = addr a.query →
    get s10 2 = addr a.out →
    Runs e m a s10 (itineraryAux e a l)
  | .reset p n z v =>
    ∀ s13 : State, Ready e a 13 s13 →
    s13.mem.read8 = m →
    get s13 0 = addr p →
    get s13 3 = addr n →
    get s13 5 = addr z →
    get s13 7 = addr v →
    get s13 1 = addr a.query →
    get s13 2 = addr a.out →
    Runs e m a s13 (itineraryAux e a l)
  | .pair p n z v i =>
    ∀ s14 : State, Ready e a 14 s14 →
    s14.mem.read8 = m →
    get s14 0 = addr p →
    get s14 3 = addr n →
    get s14 5 = addr z →
    get s14 7 = addr v →
    get s14 8 = addr i →
    get s14 1 = addr a.query →
    get s14 2 = addr a.out →
    Runs e m a s14 (itineraryAux e a l)
  | .bump p n z v i =>
    ∀ s20 : State, Ready e a 20 s20 →
    s20.mem.read8 = m →
    get s20 0 = addr p →
    get s20 3 = addr n →
    get s20 5 = addr z →
    get s20 7 = addr v →
    get s20 8 = addr i →
    get s20 1 = addr a.query →
    get s20 2 = addr a.out →
    Runs e m a s20 (itineraryAux e a l)
  | .hit v =>
    ∀ s23 : State, Ready e a 23 s23 →
    s23.mem.read8 = m →
    get s23 7 = addr v →
    get s23 2 = addr a.out →
    Runs e m a s23 (itineraryAux e a l)
  | .skip p n z =>
    ∀ s26 : State, Ready e a 26 s26 →
    s26.mem.read8 = m →
    get s26 0 = addr p →
    get s26 3 = addr n →
    get s26 5 = addr z →
    get s26 1 = addr a.query →
    get s26 2 = addr a.out →
    Runs e m a s26 (itineraryAux e a l)
  | .miss =>
    ∀ s30 : State, Ready e a 30 s30 →
    s30.mem.read8 = m →
    get s30 2 = addr a.out →
    Runs e m a s30 (itineraryAux e a l)

private theorem removeSize {n z : Nat} (le : 40+z ≤ n) :
    addr n - addr (40+z) = addr (n-(40+z)) := by
  have eq : addr (n-(40+z)) + addr (40+z) = addr n := by
    rw [← BitVec.ofNat_add,Nat.sub_add_cancel le]
  bv_omega

private theorem diffWords {x y : Nat} (hx : x < 2^64) (hy : y < 2^64) :
    (addr x ≠ addr y) ↔ x ≠ y := by
  simp only [ne_eq,← BitVec.toNat_inj,BitVec.toNat_ofNat,Nat.mod_eq_of_lt hx,Nat.mod_eq_of_lt hy]

private theorem play_start (ha : admitted e m a) (he : Entry m a) {l : List Block}
    (ih : Follow e m a l (.test (a.table+16) (SigFind.bytes a.rows)))
    : Follow e m a (.start::l) (.start) := by
  intro s0 H0 mem rp rq ro
  obtain ⟨step0,H1⟩ := readStep ha (s := s0) H0 3 0 0 (a.table) (by decide)
    (by unfold lengthOf;decide) rfl (by rw [rp,← BitVec.ofNat_add];rfl) (usedCell he).permit
  have read0 : u64At s0.mem.read8 (a.table) = SigFind.bytes a.rows := by
    rw [mem];exact he.used
  rw [read0] at step0 H1
  let s1 := (put s0 3 (addr (SigFind.bytes a.rows))).advancePC
  let s2 := (put s1 0 (addr (a.table+16))).advancePC
  obtain ⟨step1,H2⟩ := logicalStep ha (s := s1) H1 0 (addr (a.table+16))
    (by decide) (by unfold lengthOf;decide) (immOp .ADD 0 0 16) rfl (by
      rw [immAdd,show get s1 0 = _ from rp];change (put s1 0 (addr a.table + addr 16)).advancePC = _;rw [← BitVec.ofNat_add])
    (Event.mk.injEq .. |>.mpr ⟨H1.pc,H1.sp,rfl,rfl⟩) rfl rfl
  exact thenRun step0 (thenRun step1 (ih s2 H2 mem rfl rfl rq ro))
private theorem play_test (ha : admitted e m a) (_he : Entry m a) {p n : Nat} {l : List Block}
    (bound : n < 2^64)
    (ih : Follow e m a l (if n = 0 then .miss else .count p n))
    : Follow e m a (.test::l) (.test p n) := by
  intro s2 H2 mem rp rn rq ro
  have step2 := single ha.1 H2.mem.loaded H2.running H2.pc (by unfold lengthOf;decide)
    (.cbz .W64 false (r 3) 112) rfl rfl rfl (ifZero _ _ _ _ rn bound) (Event.mk.injEq .. |>.mpr ⟨H2.pc,H2.sp,rfl,rfl⟩)
  refine thenRun step2 (?_)
  by_cases choice : n = 0
  · rw [ite_eq_left choice] at ih
    rw [decide_eq_true choice]
    exact ih _ (H2.jump 112 rfl) mem ro
  rw [ite_eq_right choice] at ih
  rw [decide_eq_false choice]
  exact ih _ H2.follow mem rp rn rq ro

private theorem play_count (ha : admitted e m a) (he : Entry m a) {p n k : Nat} {l : List Block}
    (cell : Input a (p+8)) (readK : u64At m (p+8) = k)
    (ih : Follow e m a l (if k ≠ a.keys then .skip p n (128+48*k) else .valid p n (128+48*k)))
    : Follow e m a (.count p::l) (.count p n) := by
  intro s3 H3 mem rp rn rq ro
  have hk : k < 2^64 := readK ▸ SeenSize.u64At_lt m (p+8)
  have hq : a.keys < 2^64 := he.count ▸ SeenSize.u64At_lt m a.query
  obtain ⟨step3,H4⟩ := readStep ha (s := s3) H3 4 0 8 (p+8) (by decide)
    (by unfold lengthOf;decide) rfl (by rw [rp,← BitVec.ofNat_add]) (cell).permit
  have read3 : u64At s3.mem.read8 (p+8) = k := by
    rw [mem];exact readK
  rw [read3] at step3 H4
  let s4 := (put s3 4 (addr (k))).advancePC
  let s5 := (put s4 5 (addr 48)).advancePC
  obtain ⟨step4,H5⟩ := logicalStep ha (s := s4) H4 5 (addr 48)
    (by decide) (by unfold lengthOf;decide) (movZ 5 48) rfl (by
      rw [movZStep];rfl)
    (Event.mk.injEq .. |>.mpr ⟨H4.pc,H4.sp,rfl,rfl⟩) rfl rfl
  let s6 := (put s5 5 (addr (48*k))).advancePC
  obtain ⟨step5,H6⟩ := logicalStep ha (s := s5) H5 5 (addr (48*k))
    (by decide) (by unfold lengthOf;decide) (.dataProc3 .W64 .MADD (r 5) (r 4) (r 5) .xzr) rfl (by
      change (put s5 5 (0#64 + addr k * addr 48)).advancePC = _
      rw [BitVec.zero_add,← BitVec.ofNat_mul,Nat.mul_comm k])
    (Event.mk.injEq .. |>.mpr ⟨H5.pc,H5.sp,rfl,rfl⟩) rfl rfl
  let s7 := (put s6 5 (addr (128+48*k))).advancePC
  obtain ⟨step6,H7⟩ := logicalStep ha (s := s6) H6 5 (addr (128+48*k))
    (by decide) (by unfold lengthOf;decide) (immOp .ADD 5 5 128) rfl (by
      rw [immAdd,show get s6 5 = addr (48*k) from rfl];change (put s6 5 (addr (48*k)+addr 128)).advancePC = _;rw [← BitVec.ofNat_add,Nat.add_comm (48*k)])
    (Event.mk.injEq .. |>.mpr ⟨H6.pc,H6.sp,rfl,rfl⟩) rfl rfl
  obtain ⟨step7,H8⟩ := readStep ha (s := s7) H7 6 1 0 (a.query) (by decide)
    (by unfold lengthOf;decide) rfl (by rw [show get s7 1 = _ from rq,← BitVec.ofNat_add];rfl) (countCell he).permit
  have read7 : u64At s7.mem.read8 (a.query) = a.keys := by
    change u64At s3.mem.read8 _ = _;rw [mem];exact he.count
  rw [read7] at step7 H8
  let s8 := (put s7 6 (addr (a.keys))).advancePC
  let s9 := (s8.setPState (AddWithCarry64 (get s8 4) (~~~(get s8 6)) true).2).advancePC
  have H9 := H8.flags (AddWithCarry64 (get s8 4) (~~~(get s8 6)) true).2
  have step8 : Fragment e s8 s9 (quiet e 8) :=
    single ha.1 H8.mem.loaded H8.running H8.pc (by unfold lengthOf;decide)
    (regOp .SUBS .xzr (r 4) (r 6)) rfl rfl rfl (cmpStep _ _ _ _) (Event.mk.injEq .. |>.mpr ⟨H8.pc,H8.sp,rfl,rfl⟩)
  have cond9 : ConditionHolds .NE s9.pstate = decide (k ≠ a.keys) := by
    change ConditionHolds _ (AddWithCarry64 (get s8 4) (~~~(get s8 6)) true).2 = _
    exact compareNE hk hq
  have step9 := single ha.1 H9.mem.loaded H9.running H9.pc (by unfold lengthOf;decide)
    (.bCond .NE 68) rfl rfl rfl (condBranch e.prog s9 _ 68 _ cond9) (Event.mk.injEq .. |>.mpr ⟨H9.pc,H9.sp,rfl,rfl⟩)
  refine thenRun step3 (thenRun step4 (thenRun step5 (thenRun step6 (thenRun step7 (thenRun step8 (thenRun step9 (?_)))))))
  by_cases choice : k ≠ a.keys
  · rw [ite_eq_left choice] at ih
    rw [decide_eq_true choice]
    exact ih _ (H9.jump 68 rfl) mem rp rn rfl rq ro
  rw [ite_eq_right choice] at ih
  rw [decide_eq_false choice]
  exact ih _ H9.follow mem rp rn rfl rq ro

private theorem play_valid (ha : admitted e m a) (_he : Entry m a) {p n z v : Nat} {l : List Block}
    (cell : Input a p) (readV : u64At m p = v)
    (ih : Follow e m a l (if 1 < v then .skip p n z else .reset p n z v))
    : Follow e m a (.valid p::l) (.valid p n z) := by
  intro s10 H10 mem rp rn rz rq ro
  have hv : v < 2^64 := readV ▸ SeenSize.u64At_lt m p
  obtain ⟨step10,H11⟩ := readStep ha (s := s10) H10 7 0 0 (p) (by decide)
    (by unfold lengthOf;decide) rfl (by rw [rp,← BitVec.ofNat_add];rfl) (cell).permit
  have read10 : u64At s10.mem.read8 (p) = v := by
    rw [mem];exact readV
  rw [read10] at step10 H11
  let s11 := (put s10 7 (addr (v))).advancePC
  let s12 := (s11.setPState (AddWithCarry64 (get s11 7) (~~~(1 : BitVec 64)) true).2).advancePC
  have H12 := H11.flags (AddWithCarry64 (get s11 7) (~~~(1 : BitVec 64)) true).2
  have step11 : Fragment e s11 s12 (quiet e 11) :=
    single ha.1 H11.mem.loaded H11.running H11.pc (by unfold lengthOf;decide)
    (.addSubImm .W64 .SUBS .xzr (r 7) 1 false) rfl rfl rfl (kindCmp _ _ _) (Event.mk.injEq .. |>.mpr ⟨H11.pc,H11.sp,rfl,rfl⟩)
  have cond12 : ConditionHolds .HI s12.pstate = decide (1 < v) := by
    change ConditionHolds _ (AddWithCarry64 (get s11 7) (~~~(1 : BitVec 64)) true).2 = _
    rw [condHI,show get s11 7 = addr v from rfl,addr_exact hv];rfl
  have step12 := single ha.1 H12.mem.loaded H12.running H12.pc (by unfold lengthOf;decide)
    (.bCond .HI 56) rfl rfl rfl (condBranch e.prog s12 _ 56 _ cond12) (Event.mk.injEq .. |>.mpr ⟨H12.pc,H12.sp,rfl,rfl⟩)
  refine thenRun step10 (thenRun step11 (thenRun step12 (?_)))
  by_cases choice : 1 < v
  · rw [ite_eq_left choice] at ih
    rw [decide_eq_true choice]
    exact ih _ (H12.jump 56 rfl) mem rp rn rz rq ro
  rw [ite_eq_right choice] at ih
  rw [decide_eq_false choice]
  exact ih _ H12.follow mem rp rn rz rfl rq ro

private theorem play_reset (ha : admitted e m a) (_he : Entry m a) {p n z v : Nat} {l : List Block}
    (ih : Follow e m a l (.pair p n z v 0))
    : Follow e m a (.reset::l) (.reset p n z v) := by
  intro s13 H13 mem rp rn rz rv rq ro
  let s14 := (put s13 8 (addr 0)).advancePC
  obtain ⟨step13,H14⟩ := logicalStep ha (s := s13) H13 8 (addr 0)
    (by decide) (by unfold lengthOf;decide) (movZ 8 0) rfl (by
      rw [movZStep];rfl)
    (Event.mk.injEq .. |>.mpr ⟨H13.pc,H13.sp,rfl,rfl⟩) rfl rfl
  exact thenRun step13 (ih s14 H14 mem rp rn rz rv rfl rq ro)
private theorem play_pair (ha : admitted e m a) (_he : Entry m a) {p n z v i x y : Nat} {l : List Block}
    (left : Input a (p + i + 40)) (right : Input a (a.query + i + 8))
    (rx : u64At m (p + i + 40) = x) (ry : u64At m (a.query + i + 8) = y)
    (ih : Follow e m a l (if x ≠ y then .skip p n z else .bump p n z v i))
    : Follow e m a (.pair p i::l) (.pair p n z v i) := by
  intro s14 H14 mem rp rn rz rv ri rq ro
  have hx : x < 2^64 := rx ▸ SeenSize.u64At_lt m (p + i + 40)
  have hy : y < 2^64 := ry ▸ SeenSize.u64At_lt m (a.query + i + 8)
  let s15 := (put s14 9 (addr (p + i))).advancePC
  obtain ⟨step14,H15⟩ := logicalStep ha (s := s14) H14 9 (addr (p + i))
    (by decide) (by unfold lengthOf;decide) (regOp .ADD (r 9) (r 0) (r 8)) rfl (by
      rw [addRegStep,rp,ri,← BitVec.ofNat_add])
    (Event.mk.injEq .. |>.mpr ⟨H14.pc,H14.sp,rfl,rfl⟩) rfl rfl
  obtain ⟨step15,H16⟩ := readStep ha (s := s15) H15 9 9 40 (p + i + 40) (by decide)
    (by unfold lengthOf;decide) rfl (by change addr (p+i)+addr 40 = _;rw [← BitVec.ofNat_add]) (left).permit
  have read15 : u64At s15.mem.read8 (p + i + 40) = x := by
    change u64At s14.mem.read8 _ = _;rw [mem];exact rx
  rw [read15] at step15 H16
  let s16 := (put s15 9 (addr (x))).advancePC
  let s17 := (put s16 10 (addr (a.query + i))).advancePC
  obtain ⟨step16,H17⟩ := logicalStep ha (s := s16) H16 10 (addr (a.query + i))
    (by decide) (by unfold lengthOf;decide) (regOp .ADD (r 10) (r 1) (r 8)) rfl (by
      rw [addRegStep,show get s16 1 = _ from rq,show get s16 8 = _ from ri,← BitVec.ofNat_add])
    (Event.mk.injEq .. |>.mpr ⟨H16.pc,H16.sp,rfl,rfl⟩) rfl rfl
  obtain ⟨step17,H18⟩ := readStep ha (s := s17) H17 10 10 8 (a.query + i + 8) (by decide)
    (by unfold lengthOf;decide) rfl (by change addr (a.query+i)+addr 8 = _;rw [← BitVec.ofNat_add]) (right).permit
  have read17 : u64At s17.mem.read8 (a.query + i + 8) = y := by
    change u64At s14.mem.read8 _ = _;rw [mem];exact ry
  rw [read17] at step17 H18
  let s18 := (put s17 10 (addr (y))).advancePC
  let s19 := (s18.setPState (AddWithCarry64 (get s18 9) (~~~(get s18 10)) true).2).advancePC
  have H19 := H18.flags (AddWithCarry64 (get s18 9) (~~~(get s18 10)) true).2
  have step18 : Fragment e s18 s19 (quiet e 18) :=
    single ha.1 H18.mem.loaded H18.running H18.pc (by unfold lengthOf;decide)
    (regOp .SUBS .xzr (r 9) (r 10)) rfl rfl rfl (cmpStep _ _ _ _) (Event.mk.injEq .. |>.mpr ⟨H18.pc,H18.sp,rfl,rfl⟩)
  have cond19 : ConditionHolds .NE s19.pstate = decide (x ≠ y) := by
    change ConditionHolds _ (AddWithCarry64 (get s18 9) (~~~(get s18 10)) true).2 = _
    exact compareNE hx hy
  have step19 := single ha.1 H19.mem.loaded H19.running H19.pc (by unfold lengthOf;decide)
    (.bCond .NE 28) rfl rfl rfl (condBranch e.prog s19 _ 28 _ cond19) (Event.mk.injEq .. |>.mpr ⟨H19.pc,H19.sp,rfl,rfl⟩)
  refine thenRun step14 (thenRun step15 (thenRun step16 (thenRun step17 (thenRun step18 (thenRun step19 (?_))))))
  by_cases choice : x ≠ y
  · rw [ite_eq_left choice] at ih
    rw [decide_eq_true choice]
    exact ih _ (H19.jump 28 rfl) mem rp rn rz rq ro
  rw [ite_eq_right choice] at ih
  rw [decide_eq_false choice]
  exact ih _ H19.follow mem rp rn rz rv ri rq ro

private theorem play_bump (ha : admitted e m a) (_he : Entry m a) {p n z v i : Nat} {l : List Block}
    (le : i+8 ≤ z) (bound : z < 2^64)
    (ih : Follow e m a l (if i+8 < z then .pair p n z v (i+8) else .hit v))
    : Follow e m a (.bump::l) (.bump p n z v i) := by
  intro s20 H20 mem rp rn rz rv ri rq ro
  let s21 := (put s20 8 (addr (i+8))).advancePC
  obtain ⟨step20,H21⟩ := logicalStep ha (s := s20) H20 8 (addr (i+8))
    (by decide) (by unfold lengthOf;decide) (immOp .ADD 8 8 8) rfl (by
      rw [immAdd,ri];change (put s20 8 (addr i+addr 8)).advancePC = _;rw [← BitVec.ofNat_add])
    (Event.mk.injEq .. |>.mpr ⟨H20.pc,H20.sp,rfl,rfl⟩) rfl rfl
  let s22 := (s21.setPState (AddWithCarry64 (get s21 8) (~~~(get s21 5)) true).2).advancePC
  have H22 := H21.flags (AddWithCarry64 (get s21 8) (~~~(get s21 5)) true).2
  have step21 : Fragment e s21 s22 (quiet e 21) :=
    single ha.1 H21.mem.loaded H21.running H21.pc (by unfold lengthOf;decide)
    (regOp .SUBS .xzr (r 8) (r 5)) rfl rfl rfl (cmpStep _ _ _ _) (Event.mk.injEq .. |>.mpr ⟨H21.pc,H21.sp,rfl,rfl⟩)
  have cond22 : ConditionHolds .CC s22.pstate = decide (i+8 < z) := by
    change ConditionHolds _ (AddWithCarry64 (get s21 8) (~~~(get s21 5)) true).2 = _
    rw [show get s21 5 = _ from rz];exact compareLT (by omega : i+8 < 2^64) bound
  have step22 := single ha.1 H22.mem.loaded H22.running H22.pc (by unfold lengthOf;decide)
    (.bCond .CC (-32)) rfl rfl rfl (condBranch e.prog s22 _ (-32) _ cond22) (Event.mk.injEq .. |>.mpr ⟨H22.pc,H22.sp,rfl,rfl⟩)
  refine thenRun step20 (thenRun step21 (thenRun step22 (?_)))
  by_cases choice : i+8 < z
  · rw [ite_eq_left choice] at ih
    rw [decide_eq_true choice]
    exact ih _ (H22.jump (-32) rfl) mem rp rn rz rv rfl rq ro
  rw [ite_eq_right choice] at ih
  rw [decide_eq_false choice]
  exact ih _ H22.follow mem rv ro

private theorem play_skip (ha : admitted e m a) (_he : Entry m a) {p n z : Nat} {l : List Block}
    (le : 40+z ≤ n)
    (ih : Follow e m a l (.test (p+(40+z)) (n-(40+z))))
    : Follow e m a (.skip::l) (.skip p n z) := by
  intro s26 H26 mem rp rn rz rq ro
  let s27 := (put s26 5 (addr (40+z))).advancePC
  obtain ⟨step26,H27⟩ := logicalStep ha (s := s26) H26 5 (addr (40+z))
    (by decide) (by unfold lengthOf;decide) (immOp .ADD 5 5 40) rfl (by
      rw [immAdd,rz];change (put s26 5 (addr z+addr 40)).advancePC = _;rw [← BitVec.ofNat_add,Nat.add_comm z])
    (Event.mk.injEq .. |>.mpr ⟨H26.pc,H26.sp,rfl,rfl⟩) rfl rfl
  let s28 := (put s27 0 (addr (p+(40+z)))).advancePC
  obtain ⟨step27,H28⟩ := logicalStep ha (s := s27) H27 0 (addr (p+(40+z)))
    (by decide) (by unfold lengthOf;decide) (regOp .ADD (r 0) (r 0) (r 5)) rfl (by
      rw [addRegStep,show get s27 0 = _ from rp,show get s27 5 = addr (40+z) from rfl,← BitVec.ofNat_add])
    (Event.mk.injEq .. |>.mpr ⟨H27.pc,H27.sp,rfl,rfl⟩) rfl rfl
  let s29 := (put s28 3 (addr (n-(40+z)))).advancePC
  obtain ⟨step28,H29⟩ := logicalStep ha (s := s28) H28 3 (addr (n-(40+z)))
    (by decide) (by unfold lengthOf;decide) (regOp .SUB (r 3) (r 3) (r 5)) rfl (by
      rw [subRegStep,show get s28 3 = _ from rn,show get s28 5 = addr (40+z) from rfl,removeSize le])
    (Event.mk.injEq .. |>.mpr ⟨H28.pc,H28.sp,rfl,rfl⟩) rfl rfl
  have step29 : Fragment e s29 (s29.setPC (s29.pc + (-108))) (quiet e 29) :=
    single ha.1 H29.mem.loaded H29.running H29.pc (by unfold lengthOf;decide)
    (.b (-108)) rfl rfl rfl (by simp only [Program.evalInst,execInstWithSvc]) (Event.mk.injEq .. |>.mpr ⟨H29.pc,H29.sp,rfl,rfl⟩)
  exact thenRun step26 (thenRun step27 (thenRun step28 (thenRun step29 (ih _ (H29.jump (-108) rfl) mem rfl rfl rq ro))))
private theorem play_hit (ha : admitted e m a) (he : Entry m a) {v : Nat}
    (bound : v < 2^64) (ans : v = SigFind.ref m a)
    : Follow e m a ([.hit]) (.hit v) := by
  intro s23 H23 mem rv ro
  have W23 : Output a (a.out) := outputCell he
  obtain ⟨s24,step23,H24,w23,regs24⟩ := storeNext ha (s := s23) H23 (r 7) 2 0 (a.out)
    (v) (by unfold lengthOf;decide) rfl (by rw [ro,← BitVec.ofNat_add];rfl) (rv) (bound) W23.fit W23.allow
  exact thenRun step23 (finish24 ha s24 H24 (complete mem ans w23))
private theorem play_miss (ha : admitted e m a) (he : Entry m a)
    (ans : missing = SigFind.ref m a)
    : Follow e m a ([.miss]) (.miss) := by
  intro s30 H30 mem ro
  let s31 := (put s30 7 (addr missing)).advancePC
  obtain ⟨step30,H31⟩ := logicalStep ha (s := s30) H30 7 (addr missing)
    (by decide) (by unfold lengthOf;decide) (.moveWide .W64 .MOVN (r 7) 0 0) rfl (by
      simp [Program.evalInst,execInstWithSvc,State.writeReg,missing] <;> rfl)
    (Event.mk.injEq .. |>.mpr ⟨H30.pc,H30.sp,rfl,rfl⟩) rfl rfl
  have W31 : Output a (a.out) := outputCell he
  obtain ⟨s32,step31,H32,w31,regs32⟩ := storeNext ha (s := s31) H31 (r 7) 2 0 (a.out)
    (missing) (by unfold lengthOf;decide) rfl (by rw [show get s31 2 = _ from ro,← BitVec.ofNat_add];rfl) (rfl) (by decide) W31.fit W31.allow
  exact thenRun step30 (thenRun step31 (finish32 ha s32 H32 (complete mem ans w31)))
private theorem replay (ha : admitted e m a) (he : Entry m a) {st : Stage} {l : List Block}
    (h : Legal m a st l) : Follow e m a l st := by
  induction h with
  | start _ ih => exact play_start ha he ih
  | test bound _ ih => exact play_test ha he bound ih
  | count cell readK _ ih => exact play_count ha he cell readK ih
  | valid cell readV _ ih => exact play_valid ha he cell readV ih
  | reset _ ih => exact play_reset ha he ih
  | pair left right rx ry _ ih => exact play_pair ha he left right rx ry ih
  | bump le bound _ ih => exact play_bump ha he le bound ih
  | hit bound ans => exact play_hit ha he bound ans
  | skip le _ ih => exact play_skip ha he le ih
  | miss ans => exact play_miss ha he ans
end

theorem execution (e : Env) (m : Lantern.Reference.Memory) (a : Args)
    (he : Entry m a) (ha : admitted e m a) : Runs e m a e.state (footprint e a) := by
  let s0 := e.state
  have mem : s0.mem.read8 = m := funext ha.2.memory
  have v0 : get s0 0 = addr a.table := ha.2.argRegs 0 (by simp [argsList])
  have v1 : get s0 1 = addr a.query := ha.2.argRegs 1 (by simp [argsList])
  have out : get s0 2 = addr a.out := ha.2.argRegs 2 (by simp [argsList])
  have H0 : Ready e a 0 s0 := by
    refine ⟨?_,ha.2.running,⟨ha.2.loaded,fun _ => rfl,fun _ h => h⟩,rfl,rfl,fun _ _ _ => rfl⟩
    unfold s0 pcAt;rw [ha.2.pc,ha.1.offset]

  exact replay ha he (legal he).1 s0 H0 mem v0 v1 out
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
    fun _ _ h => h.elim, fun _ => rfl, ?_, ?_, hs.steps, rfl⟩, retOk.1⟩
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

abbrev ControlTrace := Lantern.Reference.SigFind.ControlTrace machine controlExecution

theorem controlTrace : ControlTrace := by
  intro e₁ e₂ m₁ m₂ a f₁ f₂ pcs₁ pcs₂ he₁ he₂ ha₁ ha₂ hp _hm ex₁ ex₂
  obtain ⟨_, hw₁, _⟩ := execution e₁ m₁ a he₁ ha₁
  obtain ⟨_, hw₂, _⟩ := execution e₂ m₂ a he₂ ha₂
  obtain ⟨t₁, hx₁, rfl⟩ := ex₁
  obtain ⟨t₂, hx₂, rfl⟩ := ex₂
  rw [(DWalk.unique hx₁ hw₁).2, (DWalk.unique hx₂ hw₂).2]
  exact congrArg (List.map Event.pc) (sameLog (a := a) hp)


private def sampleArgs : Args :=
  ⟨.minimal,0x2000000,0x2002000,0x2011000,[],0,List.replicate 16 0⟩
private def sampleBase : Lantern.Reference.Address := 0x37b040
private def sampleProg : Program := .ofWords sampleBase (instWords .minimal).toList
private def sampleData (_p : Lantern.Reference.Address) : BitVec 8 :=
  0
private def sampleMem : Arm64.Memory := {
  cells := fun p => if sampleBase.toNat ≤ p.toNat ∧ p.toNat < sampleBase.toNat + 136 then
    some (some Perm.rx, (sampleProg).code[(p - sampleBase).toNat]!)
    else some (some Perm.rw, sampleData p)
}
private def sampleEnv : Env := {
  state := {
    pc := sampleBase
    sp := 0x3000000
    regs := ((RegFile.empty.write 0 (addr sampleArgs.table)).write 1 (addr sampleArgs.query)).write 2 (addr sampleArgs.out)
    mem := (sampleMem)
    status := .Running
  }
  prog := (sampleProg)
  base := sampleBase
  textBytes := 136
  calleeName := fun _ => ""
  mkEvent := event
  stackBytes := 0
  entryOffset := 0
}

private theorem sampleLoaded : (sampleProg).CodeLoaded (sampleMem) := by
  unfold Program.CodeLoaded
  refine ⟨by decide, by decide, ?_⟩
  intro i hi
  change i < 136 at hi
  have hp : (sampleBase + addr i).toNat = 0x37b040 + i := by
    rw [BitVec.toNat_add, BitVec.toNat_ofNat, show sampleBase.toNat = 0x37b040 from rfl,
      Nat.mod_eq_of_lt (by omega : i < 2 ^ 64), Nat.mod_eq_of_lt (by omega)]
  have hi' : (sampleBase + addr i - sampleBase).toNat = i := by
    rw [show sampleBase + addr i - sampleBase = addr i by bv_omega]
    rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]
  have hc : (sampleMem).cells (sampleBase + addr i) = some (some Perm.rx, (sampleProg).code[i]) := by
    simp only [sampleMem, hp, show sampleBase.toNat = 0x37b040 from rfl, hi']
    rw [ite_eq_left (by omega : 0x37b040 ≤ 0x37b040 + i ∧ 0x37b040 + i < 0x37b040 + 136),
      getElem!_pos (sampleProg).code i hi]
  change (sampleMem).read8 (sampleBase + addr i) = _ ∧ (sampleMem).perm (sampleBase + addr i) = some Perm.rx ∧
    (sampleMem).isLazyFree (sampleBase + addr i) = false
  simp [Arm64.Memory.read8, Arm64.Memory.perm, Arm64.Memory.isLazyFree, hc] <;> exact ⟨rfl, rfl⟩

private theorem samplePerm (q : Lantern.Reference.Address) (hq : 0x37b040 + 136 ≤ q.toNat) :
    (sampleMem).canRead q 1 = true ∧ (sampleMem).canWrite q 1 = true := by
  have hc : (sampleMem).cells q = some (some Perm.rw, sampleData q) := by
    change (if 0x37b040 ≤ q.toNat ∧ q.toNat < 0x37b040 + 136 then _ else _) = _
    rw [ite_eq_right (by omega : ¬(0x37b040 ≤ q.toNat ∧ q.toNat < 0x37b040 + 136))]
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
      | 0 | 1 | 2 => rfl
      | _ + 3 => change _ < 3 at hi; omega
    · intro q hq
      change 0x3000000 - 0 ≤ q.toNat ∧ q.toNat < 0x3000000 at hq
      omega
    · intro q hq h
      change Writable sampleArgs q at hq
      have hw : Within 0x2011000 8 q := hq
      unfold Within at hw
      change 0x37b040 ≤ q.toNat ∧ q.toNat < 0x37b040 + 136 at h
      omega
    · intro q hq
      change 0x3000000 - 0 ≤ q.toNat ∧ q.toNat < 0x3000000 at hq
      omega
    · intro q hq
      change Within 0x2000000 16 q ∨ Within 0x2002000 136 q at hq
      unfold Within at hq
      exact ((samplePerm) q (by omega)).1
    · intro q hq
      change Writable sampleArgs q at hq
      have hw : Within 0x2011000 8 q := hq
      unfold Within at hw
      exact (samplePerm) q (by omega)

end Lantern.Proofs.ARM64.lantern_sig_find

namespace Lantern.ARM64.lantern_sig_find

abbrev machine := Lantern.Proofs.ARM64.lantern_sig_find.machine
abbrev stepBound := Lantern.Proofs.ARM64.lantern_sig_find.stepBound

theorem equal : Lantern.Reference.SigFind.spec.Equal .arm64 stepBound machine :=
  Lantern.Proofs.ARM64.lantern_sig_find.equal

theorem publicTrace : Lantern.Reference.SigFind.spec.PublicTrace machine :=
  Lantern.Proofs.ARM64.lantern_sig_find.publicTrace

theorem nonVacuity : ∃ e m a, Lantern.Reference.SigFind.spec.entry m a ∧ machine.admissible e m a :=
  Lantern.Proofs.ARM64.lantern_sig_find.nonVacuity

theorem controlTrace : Lantern.Proofs.ARM64.lantern_sig_find.ControlTrace :=
  Lantern.Proofs.ARM64.lantern_sig_find.controlTrace

end Lantern.ARM64.lantern_sig_find
