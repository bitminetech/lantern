import LanternProofs.ARM64.lantern_node_size.Steps
import LanternReference.EpochReset
import LanternProofs.ARM64.lantern_seen_size.TailOps
import LanternProofs.ARM64.lantern_store_size.Execution
import LanternReference.GetMaxPayloadGasLimit
import LanternProofs.SigFindIndexed
import LanternModels.ARM64.lantern_sig_find_indexedImage
import LanternProofs.ARM64.lantern_app_store_slot.Loop

namespace Lantern.Proofs.ARM64.lantern_sig_find_indexed

open Lantern.Proofs.SeenSize (addr_exact)
open Lantern.Proofs.SigFindIndexed
open Lantern.Reference.SigFind (missing)
open Lantern.Reference.EpochReset (Write)
open Lantern.Proofs.ARM64.lantern_seen_size (lsr lsl add adds cbnz)
open Arm64 Lantern.Contract Lantern.Models Lantern.Models.ARM64
open Lantern.Reference Lantern.Reference.SigFindIndexed
open Lantern.Proofs.ARM64.Contract Lantern.Proofs.ARM64.Helpers Lantern.Proofs.ARM64.Helpers.Mem
open Lantern.Proofs.ARM64.lantern_app_store_slot
  (r get put load movZ regOp retInst event loadStep movZStep immOp subResult cmpStep subC subZ addRegStep subRegStep retStep
    getPutSame getPutOther getNext getPc pcAt advancePcAt pcForward)

set_option linter.unusedSimpArgs false
set_option maxHeartbeats 3800000
set_option maxRecDepth 6144

private abbrev contract := spec

abbrev stepBound (_ : Lantern.Reference.Memory) (a : Args) := 9*(SigFind.bytes a.rows+3)
abbrev Shape := Preset
abbrev shape (a : Args) := a.preset
def instWords : Shape → Array (BitVec 32)
  | .mainnet => lantern_sig_find_indexed.words0
  | .minimal => lantern_sig_find_indexed.words0
def lengthOf (_ : Shape) := 73

private abbrev field (dst base : Nat) (off : BitVec 64) : Instr :=
  .ldr .W64 .X64 false (r dst) (.Offset (r base) off)

private abbrev publish (src : Reg) (base : Nat) (off : BitVec 64) : Instr :=
  .str .X64 src (.Offset (r base) off)

def instruction (_p : Shape) : Nat → Instr
  | 0 => field 5 0 0
  | 1 => immOp .ADD 0 0 16
  | 2 => .cbz .W64 false (r 5) 268
  | 3 => field 6 0 8
  | 4 => field 7 1 0
  | 5 => regOp .SUBS .xzr (r 6) (r 7)
  | 6 => .bCond .NE 224
  | 7 => field 6 0 0
  | 8 => .addSubImm .W64 .SUBS .xzr (r 6) 1 false
  | 9 => .bCond .HI 212
  | 10 => movZ 8 0
  | 11 => regOp .ADD (r 9) (r 0) (r 8)
  | 12 => field 9 9 40
  | 13 => regOp .ADD (r 10) (r 1) (r 8)
  | 14 => field 10 10 8
  | 15 => regOp .SUBS .xzr (r 9) (r 10)
  | 16 => .bCond .NE 184
  | 17 => immOp .ADD 8 8 8
  | 18 => .addSubImm .W64 .SUBS .xzr (r 8) 128 false
  | 19 => .bCond .CC (-32)
  | 20 => movZ 8 0
  | 21 => field 7 1 0
  | 22 => regOp .SUBS .xzr (r 8) (r 7)
  | 23 => .bCond .CS 140
  | 24 => lsl 9 8 3
  | 25 => regOp .ADD (r 9) (r 2) (r 9)
  | 26 => field 9 9 0
  | 27 => lsl 9 9 7
  | 28 => regOp .ADD (r 9) (r 3) (r 9)
  | 29 => movZ 10 48
  | 30 => .dataProc3 .W64 .MADD (r 10) (r 8) (r 10) .xzr
  | 31 => regOp .ADD (r 10) (r 0) (r 10)
  | 32 => field 11 10 168
  | 33 => field 12 9 0
  | 34 => regOp .SUBS .xzr (r 11) (r 12)
  | 35 => .bCond .NE 108
  | 36 => field 11 10 176
  | 37 => field 12 9 8
  | 38 => regOp .SUBS .xzr (r 11) (r 12)
  | 39 => .bCond .NE 92
  | 40 => field 11 10 184
  | 41 => field 12 9 16
  | 42 => regOp .SUBS .xzr (r 11) (r 12)
  | 43 => .bCond .NE 76
  | 44 => field 11 10 192
  | 45 => field 12 9 24
  | 46 => regOp .SUBS .xzr (r 11) (r 12)
  | 47 => .bCond .NE 60
  | 48 => field 11 10 200
  | 49 => field 12 9 32
  | 50 => regOp .SUBS .xzr (r 11) (r 12)
  | 51 => .bCond .NE 44
  | 52 => field 11 10 208
  | 53 => field 12 9 40
  | 54 => regOp .SUBS .xzr (r 11) (r 12)
  | 55 => .bCond .NE 28
  | 56 => immOp .ADD 8 8 1
  | 57 => .b (-144)
  | 58 => field 6 0 0
  | 59 => publish (r 6) 4 0
  | 60 => movZ 0 0
  | 61 => retInst
  | 62 => field 6 0 8
  | 63 => movZ 7 48
  | 64 => .dataProc3 .W64 .MADD (r 7) (r 6) (r 7) .xzr
  | 65 => immOp .ADD 7 7 168
  | 66 => regOp .ADD (r 0) (r 0) (r 7)
  | 67 => regOp .SUB (r 5) (r 5) (r 7)
  | 68 => .b (-264)
  | 69 => .moveWide .W64 .MOVN (r 6) 0 0
  | 70 => publish (r 6) 4 0
  | 71 => movZ 0 0
  | 72 => retInst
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

private theorem finish60 {e : Env} {a : Args} {m : Lantern.Reference.Memory}
    (ha : admitted e m a) (b : State) (h : Ready e a 60 b)
    (ok : Post m a 0 b.mem.read8) : Runs e m a b [quiet e 60, quiet e 61] := by
  have pc := h.pc
  have loaded : e.prog.CodeLoaded b.mem := h.mem.loaded
  let d := (put b 0 0).advancePC
  let f := d.setPC (ret e)
  have pd : d.pc = pcAt e 61 := advancePcAt (s := put b 0 0) pc
  have saved (k : Nat) (lo : 18 ≤ k) (up : k ≤ 30) : get d k = get e.state k := by
    have same : get b k = get b k := rfl
    simp only [d,getNext,getPutOther _ _ _ _ (apartReg lo up (by decide : 0 < 18)),same]
    exact h.saved k lo up
  have last : e.prog.evalInst retInst d = f := by
    rw [retStep,saved 30 (by decide) (by decide)]
    rfl
  have fetched := fetch (s := d) (i := ⟨61,by unfold lengthOf;decide⟩) ha.1 loaded pd
  rw [show instruction (shape a) 61 = retInst by rfl] at fetched
  have done := DWalk.last (s := d) (prog := e.prog) (mkEv := e.mkEvent) h.running
    fetched (by rfl) (by rw [last]; exact h.running)
  have obs : e.mkEvent retInst d = quiet e 61 := by
    rw [ha.1.mkEvent]
    exact Event.mk.injEq .. |>.mpr ⟨pd,h.sp,rfl,rfl⟩
  rw [last,obs] at done

  have third : Fragment e b d (quiet e 60) :=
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
  have fetched := fetch (s := d) (i := ⟨72,by unfold lengthOf;decide⟩) ha.1 loaded pd
  rw [show instruction (shape a) 72 = retInst by rfl] at fetched
  have done := DWalk.last (s := d) (prog := e.prog) (mkEv := e.mkEvent) h.running
    fetched (by rfl) (by rw [last]; exact h.running)
  have obs : e.mkEvent retInst d = quiet e 72 := by
    rw [ha.1.mkEvent]
    exact Event.mk.injEq .. |>.mpr ⟨pd,h.sp,rfl,rfl⟩
  rw [last,obs] at done

  have third : Fragment e b d (quiet e 71) :=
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

private theorem kindCmp (p : Program) (s : State) (d : Nat) (v : BitVec 12) :
    p.evalInst (.addSubImm .W64 .SUBS .xzr (r d) v false) s =
      (s.setPState (AddWithCarry64 (get s d) (~~~(v.zeroExtend 64)) true).2).advancePC := by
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
    readLog e 3 (p+8) :: readLog e 4 (a.query) :: quiet e 5 :: quiet e 6 :: itineraryAux e a l
  | .valid p :: l =>
    readLog e 7 (p) :: quiet e 8 :: quiet e 9 :: itineraryAux e a l
  | .reset :: l =>
    quiet e 10 :: itineraryAux e a l
  | .pair p i :: l =>
    quiet e 11 :: readLog e 12 (p + i + 40) :: quiet e 13 :: readLog e 14 (a.query + i + 8) :: quiet e 15 :: quiet e 16 :: itineraryAux e a l
  | .bump :: l =>
    quiet e 17 :: quiet e 18 :: quiet e 19 :: itineraryAux e a l
  | .beginKeys :: l =>
    quiet e 20 :: itineraryAux e a l
  | .testKey :: l =>
    readLog e 21 (a.query) :: quiet e 22 :: quiet e 23 :: itineraryAux e a l
  | .loadKey j :: l =>
    quiet e 24 :: quiet e 25 :: readLog e 26 (a.indices+8*j) :: quiet e 27 :: quiet e 28 :: quiet e 29 :: quiet e 30 :: quiet e 31 :: itineraryAux e a l
  | .keyWord p j u d :: l => match d with
    | 0 => readLog e 32 (p+48*j+(168+8*0)) :: readLog e 33 (a.validators+128*u+8*0) :: quiet e 34 :: quiet e 35 :: itineraryAux e a l
    | 1 => readLog e 36 (p+48*j+(168+8*1)) :: readLog e 37 (a.validators+128*u+8*1) :: quiet e 38 :: quiet e 39 :: itineraryAux e a l
    | 2 => readLog e 40 (p+48*j+(168+8*2)) :: readLog e 41 (a.validators+128*u+8*2) :: quiet e 42 :: quiet e 43 :: itineraryAux e a l
    | 3 => readLog e 44 (p+48*j+(168+8*3)) :: readLog e 45 (a.validators+128*u+8*3) :: quiet e 46 :: quiet e 47 :: itineraryAux e a l
    | 4 => readLog e 48 (p+48*j+(168+8*4)) :: readLog e 49 (a.validators+128*u+8*4) :: quiet e 50 :: quiet e 51 :: itineraryAux e a l
    | (_+5) => readLog e 52 (p+48*j+(168+8*5)) :: readLog e 53 (a.validators+128*u+8*5) :: quiet e 54 :: quiet e 55 :: itineraryAux e a l
  | .nextKey :: l =>
    quiet e 56 :: quiet e 57 :: itineraryAux e a l
  | .hit p :: l =>
    readLog e 58 (p) :: writeLog e 59 (a.out) :: quiet e 60 :: quiet e 61 :: itineraryAux e a l
  | .skip p :: l =>
    readLog e 62 (p+8) :: quiet e 63 :: quiet e 64 :: quiet e 65 :: quiet e 66 :: quiet e 67 :: quiet e 68 :: itineraryAux e a l
  | .miss :: l =>
    quiet e 69 :: writeLog e 70 (a.out) :: quiet e 71 :: quiet e 72 :: itineraryAux e a l
def footprint (e : Env) (a : Args) := itineraryAux e a (plan a)

private theorem boundAux (e : Env) (m : Lantern.Reference.Memory) (a : Args) (he : Entry m a)
    {st : Stage} {l : List Block} (h : Legal m a st l) : Safe e a (itineraryAux e a l) (9*l.length) := by
  have stop : Safe e a [] 0 := ⟨by simp,rfl,by simp,by simp⟩
  induction h with
  | @start l _ ih =>
    exact ((ih.skip 1).io 0 false (a.table) 8 (usedCell he).permit).raise (by simp only [List.length_cons,List.length_nil]; omega)
  | @test p n l bound _ ih =>
    exact (ih.skip 2).raise (by simp only [List.length_cons,List.length_nil]; omega)
  | @count p n k l cell readK _ ih =>
    exact ((((ih.skip 6).skip 5).io 4 false (a.query) 8 (countCell he).permit).io 3 false (p+8) 8 (cell).permit).raise (by simp only [List.length_cons,List.length_nil]; omega)
  | @valid p n v l cell readV _ ih =>
    exact (((ih.skip 9).skip 8).io 7 false (p) 8 (cell).permit).raise (by simp only [List.length_cons,List.length_nil]; omega)
  | @reset p n l _ ih =>
    exact (ih.skip 10).raise (by simp only [List.length_cons,List.length_nil]; omega)
  | @pair p n i x y l left right rx ry _ ih =>
    exact ((((((ih.skip 16).skip 15).io 14 false (a.query + i + 8) 8 (right).permit).skip 13).io 12 false (p + i + 40) 8 (left).permit).skip 11).raise (by simp only [List.length_cons,List.length_nil]; omega)
  | @bump p n i l le _ ih =>
    exact (((ih.skip 19).skip 18).skip 17).raise (by simp only [List.length_cons,List.length_nil]; omega)
  | @beginKeys p n l _ ih =>
    exact (ih.skip 20).raise (by simp only [List.length_cons,List.length_nil]; omega)
  | @testKey p n j l le _ ih =>
    exact (((ih.skip 23).skip 22).io 21 false (a.query) 8 (countCell he).permit).raise (by simp only [List.length_cons,List.length_nil]; omega)
  | @loadKey p n j u l cell readU _ ih =>
    exact ((((((((ih.skip 31).skip 30).skip 29).skip 28).skip 27).io 26 false (a.indices+8*j) 8 (cell).permit).skip 25).skip 24).raise (by simp only [List.length_cons,List.length_nil]; omega)
  | @keyWord p n j u d x y l small left right rx ry _ ih =>
    have six : d = 0 ∨ d = 1 ∨ d = 2 ∨ d = 3 ∨ d = 4 ∨ d = 5 := by omega
    rcases six with rfl|rfl|rfl|rfl|rfl|rfl
    · exact ((((ih.skip 35).skip 34).io 33 false (a.validators+128*u+8*0) 8 (right).permit).io 32 false (p+48*j+(168+8*0)) 8 (left).permit).raise (by simp only [List.length_cons,List.length_nil]; omega)
    · exact ((((ih.skip 39).skip 38).io 37 false (a.validators+128*u+8*1) 8 (right).permit).io 36 false (p+48*j+(168+8*1)) 8 (left).permit).raise (by simp only [List.length_cons,List.length_nil]; omega)
    · exact ((((ih.skip 43).skip 42).io 41 false (a.validators+128*u+8*2) 8 (right).permit).io 40 false (p+48*j+(168+8*2)) 8 (left).permit).raise (by simp only [List.length_cons,List.length_nil]; omega)
    · exact ((((ih.skip 47).skip 46).io 45 false (a.validators+128*u+8*3) 8 (right).permit).io 44 false (p+48*j+(168+8*3)) 8 (left).permit).raise (by simp only [List.length_cons,List.length_nil]; omega)
    · exact ((((ih.skip 51).skip 50).io 49 false (a.validators+128*u+8*4) 8 (right).permit).io 48 false (p+48*j+(168+8*4)) 8 (left).permit).raise (by simp only [List.length_cons,List.length_nil]; omega)
    · exact ((((ih.skip 55).skip 54).io 53 false (a.validators+128*u+8*5) 8 (right).permit).io 52 false (p+48*j+(168+8*5)) 8 (left).permit).raise (by simp only [List.length_cons,List.length_nil]; omega)
  | @nextKey p n j l _ ih =>
    exact ((ih.skip 57).skip 56).raise (by simp only [List.length_cons,List.length_nil]; omega)
  | @hit p v cell readV ans =>
    exact ((((stop.skip 61).skip 60).io 59 true (a.out) 8 (outputCell he).permit).io 58 false (p) 8 (cell).permit).raise (by simp only [List.length_cons,List.length_nil]; omega)
  | @skip p n k l cell readK le _ ih =>
    exact (((((((ih.skip 68).skip 67).skip 66).skip 65).skip 64).skip 63).io 62 false (p+8) 8 (cell).permit).raise (by simp only [List.length_cons,List.length_nil]; omega)
  | @miss ans =>
    exact ((((stop.skip 72).skip 71).io 70 true (a.out) 8 (outputCell he).permit).skip 69).raise (by simp only [List.length_cons,List.length_nil]; omega)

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
attribute [local irreducible] u64At SigFind.bytes SigFindIndexed.ref
private def Follow (e : Env) (m : Lantern.Reference.Memory) (a : Args) (l : List Block) : Stage → Prop
  | .start =>
    ∀ s0 : State, Ready e a 0 s0 →
    s0.mem.read8 = m →
    get s0 0 = addr a.table →
    get s0 1 = addr a.query →
    get s0 2 = addr a.indices →
    get s0 3 = addr a.validators →
    get s0 4 = addr a.out →
    Runs e m a s0 (itineraryAux e a l)
  | .test p n =>
    ∀ s2 : State, Ready e a 2 s2 →
    s2.mem.read8 = m →
    get s2 0 = addr p →
    get s2 5 = addr n →
    get s2 1 = addr a.query →
    get s2 2 = addr a.indices →
    get s2 3 = addr a.validators →
    get s2 4 = addr a.out →
    Runs e m a s2 (itineraryAux e a l)
  | .count p n =>
    ∀ s3 : State, Ready e a 3 s3 →
    s3.mem.read8 = m →
    get s3 0 = addr p →
    get s3 5 = addr n →
    get s3 1 = addr a.query →
    get s3 2 = addr a.indices →
    get s3 3 = addr a.validators →
    get s3 4 = addr a.out →
    Runs e m a s3 (itineraryAux e a l)
  | .valid p n =>
    ∀ s7 : State, Ready e a 7 s7 →
    s7.mem.read8 = m →
    get s7 0 = addr p →
    get s7 5 = addr n →
    get s7 1 = addr a.query →
    get s7 2 = addr a.indices →
    get s7 3 = addr a.validators →
    get s7 4 = addr a.out →
    Runs e m a s7 (itineraryAux e a l)
  | .reset p n =>
    ∀ s10 : State, Ready e a 10 s10 →
    s10.mem.read8 = m →
    get s10 0 = addr p →
    get s10 5 = addr n →
    get s10 1 = addr a.query →
    get s10 2 = addr a.indices →
    get s10 3 = addr a.validators →
    get s10 4 = addr a.out →
    Runs e m a s10 (itineraryAux e a l)
  | .pair p n i =>
    ∀ s11 : State, Ready e a 11 s11 →
    s11.mem.read8 = m →
    get s11 0 = addr p →
    get s11 5 = addr n →
    get s11 8 = addr i →
    get s11 1 = addr a.query →
    get s11 2 = addr a.indices →
    get s11 3 = addr a.validators →
    get s11 4 = addr a.out →
    Runs e m a s11 (itineraryAux e a l)
  | .bump p n i =>
    ∀ s17 : State, Ready e a 17 s17 →
    s17.mem.read8 = m →
    get s17 0 = addr p →
    get s17 5 = addr n →
    get s17 8 = addr i →
    get s17 1 = addr a.query →
    get s17 2 = addr a.indices →
    get s17 3 = addr a.validators →
    get s17 4 = addr a.out →
    Runs e m a s17 (itineraryAux e a l)
  | .beginKeys p n =>
    ∀ s20 : State, Ready e a 20 s20 →
    s20.mem.read8 = m →
    get s20 0 = addr p →
    get s20 5 = addr n →
    get s20 1 = addr a.query →
    get s20 2 = addr a.indices →
    get s20 3 = addr a.validators →
    get s20 4 = addr a.out →
    Runs e m a s20 (itineraryAux e a l)
  | .testKey p n j =>
    ∀ s21 : State, Ready e a 21 s21 →
    s21.mem.read8 = m →
    get s21 0 = addr p →
    get s21 5 = addr n →
    get s21 8 = addr j →
    get s21 1 = addr a.query →
    get s21 2 = addr a.indices →
    get s21 3 = addr a.validators →
    get s21 4 = addr a.out →
    Runs e m a s21 (itineraryAux e a l)
  | .loadKey p n j =>
    ∀ s24 : State, Ready e a 24 s24 →
    s24.mem.read8 = m →
    get s24 0 = addr p →
    get s24 5 = addr n →
    get s24 8 = addr j →
    get s24 1 = addr a.query →
    get s24 2 = addr a.indices →
    get s24 3 = addr a.validators →
    get s24 4 = addr a.out →
    Runs e m a s24 (itineraryAux e a l)
  | .keyWord p n j u 0 =>
    ∀ s32 : State, Ready e a 32 s32 →
    s32.mem.read8 = m →
    get s32 0 = addr p →
    get s32 5 = addr n →
    get s32 8 = addr j →
    get s32 9 = addr (a.validators+128*u) →
    get s32 10 = addr (p+48*j) →
    get s32 1 = addr a.query →
    get s32 2 = addr a.indices →
    get s32 3 = addr a.validators →
    get s32 4 = addr a.out →
    Runs e m a s32 (itineraryAux e a l)
  | .keyWord p n j u 1 =>
    ∀ s36 : State, Ready e a 36 s36 →
    s36.mem.read8 = m →
    get s36 0 = addr p →
    get s36 5 = addr n →
    get s36 8 = addr j →
    get s36 9 = addr (a.validators+128*u) →
    get s36 10 = addr (p+48*j) →
    get s36 1 = addr a.query →
    get s36 2 = addr a.indices →
    get s36 3 = addr a.validators →
    get s36 4 = addr a.out →
    Runs e m a s36 (itineraryAux e a l)
  | .keyWord p n j u 2 =>
    ∀ s40 : State, Ready e a 40 s40 →
    s40.mem.read8 = m →
    get s40 0 = addr p →
    get s40 5 = addr n →
    get s40 8 = addr j →
    get s40 9 = addr (a.validators+128*u) →
    get s40 10 = addr (p+48*j) →
    get s40 1 = addr a.query →
    get s40 2 = addr a.indices →
    get s40 3 = addr a.validators →
    get s40 4 = addr a.out →
    Runs e m a s40 (itineraryAux e a l)
  | .keyWord p n j u 3 =>
    ∀ s44 : State, Ready e a 44 s44 →
    s44.mem.read8 = m →
    get s44 0 = addr p →
    get s44 5 = addr n →
    get s44 8 = addr j →
    get s44 9 = addr (a.validators+128*u) →
    get s44 10 = addr (p+48*j) →
    get s44 1 = addr a.query →
    get s44 2 = addr a.indices →
    get s44 3 = addr a.validators →
    get s44 4 = addr a.out →
    Runs e m a s44 (itineraryAux e a l)
  | .keyWord p n j u 4 =>
    ∀ s48 : State, Ready e a 48 s48 →
    s48.mem.read8 = m →
    get s48 0 = addr p →
    get s48 5 = addr n →
    get s48 8 = addr j →
    get s48 9 = addr (a.validators+128*u) →
    get s48 10 = addr (p+48*j) →
    get s48 1 = addr a.query →
    get s48 2 = addr a.indices →
    get s48 3 = addr a.validators →
    get s48 4 = addr a.out →
    Runs e m a s48 (itineraryAux e a l)
  | .keyWord p n j u (_+5) =>
    ∀ s52 : State, Ready e a 52 s52 →
    s52.mem.read8 = m →
    get s52 0 = addr p →
    get s52 5 = addr n →
    get s52 8 = addr j →
    get s52 9 = addr (a.validators+128*u) →
    get s52 10 = addr (p+48*j) →
    get s52 1 = addr a.query →
    get s52 2 = addr a.indices →
    get s52 3 = addr a.validators →
    get s52 4 = addr a.out →
    Runs e m a s52 (itineraryAux e a l)
  | .nextKey p n j =>
    ∀ s56 : State, Ready e a 56 s56 →
    s56.mem.read8 = m →
    get s56 0 = addr p →
    get s56 5 = addr n →
    get s56 8 = addr j →
    get s56 1 = addr a.query →
    get s56 2 = addr a.indices →
    get s56 3 = addr a.validators →
    get s56 4 = addr a.out →
    Runs e m a s56 (itineraryAux e a l)
  | .hit p =>
    ∀ s58 : State, Ready e a 58 s58 →
    s58.mem.read8 = m →
    get s58 0 = addr p →
    get s58 4 = addr a.out →
    Runs e m a s58 (itineraryAux e a l)
  | .skip p n =>
    ∀ s62 : State, Ready e a 62 s62 →
    s62.mem.read8 = m →
    get s62 0 = addr p →
    get s62 5 = addr n →
    get s62 1 = addr a.query →
    get s62 2 = addr a.indices →
    get s62 3 = addr a.validators →
    get s62 4 = addr a.out →
    Runs e m a s62 (itineraryAux e a l)
  | .miss =>
    ∀ s69 : State, Ready e a 69 s69 →
    s69.mem.read8 = m →
    get s69 4 = addr a.out →
    Runs e m a s69 (itineraryAux e a l)

private theorem removeSize {n z : Nat} (le : 168+48*z ≤ n) :
    addr n - addr (168+48*z) = addr (n-(168+48*z)) := by
  have eq : addr (n-(168+48*z)) + addr (168+48*z) = addr n := by
    rw [← BitVec.ofNat_add,Nat.sub_add_cancel le]
  bv_omega

private theorem diffWords {x y : Nat} (hx : x < 2^64) (hy : y < 2^64) :
    (addr x ≠ addr y) ↔ x ≠ y := by
  simp only [ne_eq,← BitVec.toNat_inj,BitVec.toNat_ofNat,Nat.mod_eq_of_lt hx,Nat.mod_eq_of_lt hy]

private theorem scale (x k : Nat) : addr x <<< k = addr (2^k*x) := by
  apply BitVec.eq_of_toNat_eq
  rw [BitVec.toNat_shiftLeft,Nat.shiftLeft_eq,BitVec.toNat_ofNat,
    BitVec.toNat_ofNat,Nat.mod_mul_mod,Nat.mul_comm]

private theorem play_start (ha : admitted e m a) (he : Entry m a) {l : List Block}
    (ih : Follow e m a l (.test (a.table+16) (SigFind.bytes a.rows)))
    : Follow e m a (.start::l) (.start) := by
  intro s0 H0 mem rp rq rb rw ro
  obtain ⟨step0,H1⟩ := readStep ha (s := s0) H0 5 0 0 (a.table) (by decide)
    (by unfold lengthOf;decide) rfl (by rw [rp,← BitVec.ofNat_add];rfl) (usedCell he).permit
  have read0 : u64At s0.mem.read8 (a.table) = SigFind.bytes a.rows := by
    rw [mem];exact he.used
  rw [read0] at step0 H1
  let s1 := (put s0 5 (addr (SigFind.bytes a.rows))).advancePC
  let s2 := (put s1 0 (addr (a.table+16))).advancePC
  obtain ⟨step1,H2⟩ := logicalStep ha (s := s1) H1 0 (addr (a.table+16))
    (by decide) (by unfold lengthOf;decide) (immOp .ADD 0 0 16) rfl (by
      rw [immAdd,show get s1 0 = _ from rp];change (put s1 0 (addr a.table + addr 16)).advancePC = _;rw [← BitVec.ofNat_add])
    (Event.mk.injEq .. |>.mpr ⟨H1.pc,H1.sp,rfl,rfl⟩) rfl rfl
  exact thenRun step0 (thenRun step1 (ih s2 H2 mem rfl rfl rq rb rw ro))
private theorem play_test (ha : admitted e m a) (_he : Entry m a) {p n : Nat} {l : List Block}
    (bound : n < 2^64)
    (ih : Follow e m a l (if n = 0 then .miss else .count p n))
    : Follow e m a (.test::l) (.test p n) := by
  intro s2 H2 mem rp rn rq rb rw ro
  have step2 := single ha.1 H2.mem.loaded H2.running H2.pc (by unfold lengthOf;decide)
    (.cbz .W64 false (r 5) 268) rfl rfl rfl (ifZero _ _ _ _ rn bound) (Event.mk.injEq .. |>.mpr ⟨H2.pc,H2.sp,rfl,rfl⟩)
  refine thenRun step2 (?_)
  by_cases choice : n = 0
  · rw [ite_eq_left choice] at ih
    rw [decide_eq_true choice]
    exact ih _ (H2.jump 268 rfl) mem ro
  rw [ite_eq_right choice] at ih
  rw [decide_eq_false choice]
  exact ih _ H2.follow mem rp rn rq rb rw ro

private theorem play_count (ha : admitted e m a) (he : Entry m a) {p n k : Nat} {l : List Block}
    (cell : Input a (p+8)) (readK : u64At m (p+8) = k)
    (ih : Follow e m a l (if k ≠ a.keys.length then .skip p n else .valid p n))
    : Follow e m a (.count p::l) (.count p n) := by
  intro s3 H3 mem rp rn rq rb rw ro
  have hk : k < 2^64 := readK ▸ SeenSize.u64At_lt m (p+8)
  have hq : a.keys.length < 2^64 := he.count ▸ SeenSize.u64At_lt m a.query
  obtain ⟨step3,H4⟩ := readStep ha (s := s3) H3 6 0 8 (p+8) (by decide)
    (by unfold lengthOf;decide) rfl (by rw [rp,← BitVec.ofNat_add]) (cell).permit
  have read3 : u64At s3.mem.read8 (p+8) = k := by
    rw [mem];exact readK
  rw [read3] at step3 H4
  let s4 := (put s3 6 (addr (k))).advancePC
  obtain ⟨step4,H5⟩ := readStep ha (s := s4) H4 7 1 0 (a.query) (by decide)
    (by unfold lengthOf;decide) rfl (by rw [show get s4 1 = _ from rq,← BitVec.ofNat_add];rfl) (countCell he).permit
  have read4 : u64At s4.mem.read8 (a.query) = a.keys.length := by
    change u64At s3.mem.read8 _ = _;rw [mem];exact he.count
  rw [read4] at step4 H5
  let s5 := (put s4 7 (addr (a.keys.length))).advancePC
  let s6 := (s5.setPState (AddWithCarry64 (get s5 6) (~~~(get s5 7)) true).2).advancePC
  have H6 := H5.flags (AddWithCarry64 (get s5 6) (~~~(get s5 7)) true).2
  have step5 : Fragment e s5 s6 (quiet e 5) :=
    single ha.1 H5.mem.loaded H5.running H5.pc (by unfold lengthOf;decide)
    (regOp .SUBS .xzr (r 6) (r 7)) rfl rfl rfl (cmpStep _ _ _ _) (Event.mk.injEq .. |>.mpr ⟨H5.pc,H5.sp,rfl,rfl⟩)
  have cond6 : ConditionHolds .NE s6.pstate = decide (k ≠ a.keys.length) := by
    change ConditionHolds _ (AddWithCarry64 (get s5 6) (~~~(get s5 7)) true).2 = _
    exact compareNE hk hq
  have step6 := single ha.1 H6.mem.loaded H6.running H6.pc (by unfold lengthOf;decide)
    (.bCond .NE 224) rfl rfl rfl (condBranch e.prog s6 _ 224 _ cond6) (Event.mk.injEq .. |>.mpr ⟨H6.pc,H6.sp,rfl,rfl⟩)
  refine thenRun step3 (thenRun step4 (thenRun step5 (thenRun step6 (?_))))
  by_cases choice : k ≠ a.keys.length
  · rw [ite_eq_left choice] at ih
    rw [decide_eq_true choice]
    exact ih _ (H6.jump 224 rfl) mem rp rn rq rb rw ro
  rw [ite_eq_right choice] at ih
  rw [decide_eq_false choice]
  exact ih _ H6.follow mem rp rn rq rb rw ro

private theorem play_valid (ha : admitted e m a) (_he : Entry m a) {p n v : Nat} {l : List Block}
    (cell : Input a p) (readV : u64At m p = v)
    (ih : Follow e m a l (if 1 < v then .skip p n else .reset p n))
    : Follow e m a (.valid p::l) (.valid p n) := by
  intro s7 H7 mem rp rn rq rb rw ro
  have hv : v < 2^64 := readV ▸ SeenSize.u64At_lt m p
  obtain ⟨step7,H8⟩ := readStep ha (s := s7) H7 6 0 0 (p) (by decide)
    (by unfold lengthOf;decide) rfl (by rw [rp,← BitVec.ofNat_add];rfl) (cell).permit
  have read7 : u64At s7.mem.read8 (p) = v := by
    rw [mem];exact readV
  rw [read7] at step7 H8
  let s8 := (put s7 6 (addr (v))).advancePC
  let s9 := (s8.setPState (AddWithCarry64 (get s8 6) (~~~(1 : BitVec 64)) true).2).advancePC
  have H9 := H8.flags (AddWithCarry64 (get s8 6) (~~~(1 : BitVec 64)) true).2
  have step8 : Fragment e s8 s9 (quiet e 8) :=
    single ha.1 H8.mem.loaded H8.running H8.pc (by unfold lengthOf;decide)
    (.addSubImm .W64 .SUBS .xzr (r 6) 1 false) rfl rfl rfl (kindCmp _ _ _ _) (Event.mk.injEq .. |>.mpr ⟨H8.pc,H8.sp,rfl,rfl⟩)
  have cond9 : ConditionHolds .HI s9.pstate = decide (1 < v) := by
    change ConditionHolds _ (AddWithCarry64 (get s8 6) (~~~(1 : BitVec 64)) true).2 = _
    rw [condHI,show get s8 6 = addr v from rfl,addr_exact hv];rfl
  have step9 := single ha.1 H9.mem.loaded H9.running H9.pc (by unfold lengthOf;decide)
    (.bCond .HI 212) rfl rfl rfl (condBranch e.prog s9 _ 212 _ cond9) (Event.mk.injEq .. |>.mpr ⟨H9.pc,H9.sp,rfl,rfl⟩)
  refine thenRun step7 (thenRun step8 (thenRun step9 (?_)))
  by_cases choice : 1 < v
  · rw [ite_eq_left choice] at ih
    rw [decide_eq_true choice]
    exact ih _ (H9.jump 212 rfl) mem rp rn rq rb rw ro
  rw [ite_eq_right choice] at ih
  rw [decide_eq_false choice]
  exact ih _ H9.follow mem rp rn rq rb rw ro

private theorem play_reset (ha : admitted e m a) (_he : Entry m a) {p n : Nat} {l : List Block}
    (ih : Follow e m a l (.pair p n 0))
    : Follow e m a (.reset::l) (.reset p n) := by
  intro s10 H10 mem rp rn rq rb rw ro
  let s11 := (put s10 8 (addr 0)).advancePC
  obtain ⟨step10,H11⟩ := logicalStep ha (s := s10) H10 8 (addr 0)
    (by decide) (by unfold lengthOf;decide) (movZ 8 0) rfl (by
      rw [movZStep];rfl)
    (Event.mk.injEq .. |>.mpr ⟨H10.pc,H10.sp,rfl,rfl⟩) rfl rfl
  exact thenRun step10 (ih s11 H11 mem rp rn rfl rq rb rw ro)
private theorem play_pair (ha : admitted e m a) (_he : Entry m a) {p n i x y : Nat} {l : List Block}
    (left : Input a (p + i + 40)) (right : Input a (a.query + i + 8))
    (rx : u64At m (p + i + 40) = x) (ry : u64At m (a.query + i + 8) = y)
    (ih : Follow e m a l (if x ≠ y then .skip p n else .bump p n i))
    : Follow e m a (.pair p i::l) (.pair p n i) := by
  intro s11 H11 mem rp rn ri rq rb rw ro
  have hx : x < 2^64 := rx ▸ SeenSize.u64At_lt m (p + i + 40)
  have hy : y < 2^64 := ry ▸ SeenSize.u64At_lt m (a.query + i + 8)
  let s12 := (put s11 9 (addr (p + i))).advancePC
  obtain ⟨step11,H12⟩ := logicalStep ha (s := s11) H11 9 (addr (p + i))
    (by decide) (by unfold lengthOf;decide) (regOp .ADD (r 9) (r 0) (r 8)) rfl (by
      rw [addRegStep,rp,ri,← BitVec.ofNat_add])
    (Event.mk.injEq .. |>.mpr ⟨H11.pc,H11.sp,rfl,rfl⟩) rfl rfl
  obtain ⟨step12,H13⟩ := readStep ha (s := s12) H12 9 9 40 (p + i + 40) (by decide)
    (by unfold lengthOf;decide) rfl (by change addr (p + i)+addr 40 = _;rw [← BitVec.ofNat_add]) (left).permit
  have read12 : u64At s12.mem.read8 (p + i + 40) = x := by
    change u64At s11.mem.read8 _ = _;rw [mem];exact rx
  rw [read12] at step12 H13
  let s13 := (put s12 9 (addr (x))).advancePC
  let s14 := (put s13 10 (addr (a.query + i))).advancePC
  obtain ⟨step13,H14⟩ := logicalStep ha (s := s13) H13 10 (addr (a.query + i))
    (by decide) (by unfold lengthOf;decide) (regOp .ADD (r 10) (r 1) (r 8)) rfl (by
      rw [addRegStep,show get s13 1 = _ from rq,show get s13 8 = _ from ri,← BitVec.ofNat_add])
    (Event.mk.injEq .. |>.mpr ⟨H13.pc,H13.sp,rfl,rfl⟩) rfl rfl
  obtain ⟨step14,H15⟩ := readStep ha (s := s14) H14 10 10 8 (a.query + i + 8) (by decide)
    (by unfold lengthOf;decide) rfl (by change addr (a.query + i)+addr 8 = _;rw [← BitVec.ofNat_add]) (right).permit
  have read14 : u64At s14.mem.read8 (a.query + i + 8) = y := by
    change u64At s11.mem.read8 _ = _;rw [mem];exact ry
  rw [read14] at step14 H15
  let s15 := (put s14 10 (addr (y))).advancePC
  let s16 := (s15.setPState (AddWithCarry64 (get s15 9) (~~~(get s15 10)) true).2).advancePC
  have H16 := H15.flags (AddWithCarry64 (get s15 9) (~~~(get s15 10)) true).2
  have step15 : Fragment e s15 s16 (quiet e 15) :=
    single ha.1 H15.mem.loaded H15.running H15.pc (by unfold lengthOf;decide)
    (regOp .SUBS .xzr (r 9) (r 10)) rfl rfl rfl (cmpStep _ _ _ _) (Event.mk.injEq .. |>.mpr ⟨H15.pc,H15.sp,rfl,rfl⟩)
  have cond16 : ConditionHolds .NE s16.pstate = decide (x ≠ y) := by
    change ConditionHolds _ (AddWithCarry64 (get s15 9) (~~~(get s15 10)) true).2 = _
    exact compareNE hx hy
  have step16 := single ha.1 H16.mem.loaded H16.running H16.pc (by unfold lengthOf;decide)
    (.bCond .NE 184) rfl rfl rfl (condBranch e.prog s16 _ 184 _ cond16) (Event.mk.injEq .. |>.mpr ⟨H16.pc,H16.sp,rfl,rfl⟩)
  refine thenRun step11 (thenRun step12 (thenRun step13 (thenRun step14 (thenRun step15 (thenRun step16 (?_))))))
  by_cases choice : x ≠ y
  · rw [ite_eq_left choice] at ih
    rw [decide_eq_true choice]
    exact ih _ (H16.jump 184 rfl) mem rp rn rq rb rw ro
  rw [ite_eq_right choice] at ih
  rw [decide_eq_false choice]
  exact ih _ H16.follow mem rp rn ri rq rb rw ro

private theorem play_bump (ha : admitted e m a) (_he : Entry m a) {p n i : Nat} {l : List Block}
    (le : i+8 ≤ 128)
    (ih : Follow e m a l (if i+8 < 128 then .pair p n (i+8) else .beginKeys p n))
    : Follow e m a (.bump::l) (.bump p n i) := by
  intro s17 H17 mem rp rn ri rq rb rw ro
  let s18 := (put s17 8 (addr (i+8))).advancePC
  obtain ⟨step17,H18⟩ := logicalStep ha (s := s17) H17 8 (addr (i+8))
    (by decide) (by unfold lengthOf;decide) (immOp .ADD 8 8 8) rfl (by
      rw [immAdd,ri];change (put s17 8 (addr i+addr 8)).advancePC = _;rw [← BitVec.ofNat_add])
    (Event.mk.injEq .. |>.mpr ⟨H17.pc,H17.sp,rfl,rfl⟩) rfl rfl
  let s19 := (s18.setPState (AddWithCarry64 (get s18 8) (~~~(128 : BitVec 64)) true).2).advancePC
  have H19 := H18.flags (AddWithCarry64 (get s18 8) (~~~(128 : BitVec 64)) true).2
  have step18 : Fragment e s18 s19 (quiet e 18) :=
    single ha.1 H18.mem.loaded H18.running H18.pc (by unfold lengthOf;decide)
    (.addSubImm .W64 .SUBS .xzr (r 8) 128 false) rfl rfl rfl (kindCmp _ _ _ _) (Event.mk.injEq .. |>.mpr ⟨H18.pc,H18.sp,rfl,rfl⟩)
  have cond19 : ConditionHolds .CC s19.pstate = decide (i+8 < 128) := by
    change ConditionHolds _ (AddWithCarry64 (get s18 8) (~~~(128 : BitVec 64)) true).2 = _
    exact compareLT (by omega : i+8 < 2^64) (by decide : 128 < 2^64)
  have step19 := single ha.1 H19.mem.loaded H19.running H19.pc (by unfold lengthOf;decide)
    (.bCond .CC (-32)) rfl rfl rfl (condBranch e.prog s19 _ (-32) _ cond19) (Event.mk.injEq .. |>.mpr ⟨H19.pc,H19.sp,rfl,rfl⟩)
  refine thenRun step17 (thenRun step18 (thenRun step19 (?_)))
  by_cases choice : i+8 < 128
  · rw [ite_eq_left choice] at ih
    rw [decide_eq_true choice]
    exact ih _ (H19.jump (-32) rfl) mem rp rn rfl rq rb rw ro
  rw [ite_eq_right choice] at ih
  rw [decide_eq_false choice]
  exact ih _ H19.follow mem rp rn rq rb rw ro

private theorem play_beginKeys (ha : admitted e m a) (_he : Entry m a) {p n : Nat} {l : List Block}
    (ih : Follow e m a l (.testKey p n 0))
    : Follow e m a (.beginKeys::l) (.beginKeys p n) := by
  intro s20 H20 mem rp rn rq rb rw ro
  let s21 := (put s20 8 (addr 0)).advancePC
  obtain ⟨step20,H21⟩ := logicalStep ha (s := s20) H20 8 (addr 0)
    (by decide) (by unfold lengthOf;decide) (movZ 8 0) rfl (by
      rw [movZStep];rfl)
    (Event.mk.injEq .. |>.mpr ⟨H20.pc,H20.sp,rfl,rfl⟩) rfl rfl
  exact thenRun step20 (ih s21 H21 mem rp rn rfl rq rb rw ro)
private theorem play_testKey (ha : admitted e m a) (he : Entry m a) {p n j : Nat} {l : List Block}
    (le : j ≤ a.keys.length)
    (ih : Follow e m a l (if a.keys.length ≤ j then .hit p else .loadKey p n j))
    : Follow e m a (.testKey::l) (.testKey p n j) := by
  intro s21 H21 mem rp rn rj rq rb rw ro
  have hq : a.keys.length < 2^64 := he.count ▸ SeenSize.u64At_lt m a.query
  obtain ⟨step21,H22⟩ := readStep ha (s := s21) H21 7 1 0 (a.query) (by decide)
    (by unfold lengthOf;decide) rfl (by rw [rq,← BitVec.ofNat_add];rfl) (countCell he).permit
  have read21 : u64At s21.mem.read8 (a.query) = a.keys.length := by
    rw [mem];exact he.count
  rw [read21] at step21 H22
  let s22 := (put s21 7 (addr (a.keys.length))).advancePC
  let s23 := (s22.setPState (AddWithCarry64 (get s22 8) (~~~(get s22 7)) true).2).advancePC
  have H23 := H22.flags (AddWithCarry64 (get s22 8) (~~~(get s22 7)) true).2
  have step22 : Fragment e s22 s23 (quiet e 22) :=
    single ha.1 H22.mem.loaded H22.running H22.pc (by unfold lengthOf;decide)
    (regOp .SUBS .xzr (r 8) (r 7)) rfl rfl rfl (cmpStep _ _ _ _) (Event.mk.injEq .. |>.mpr ⟨H22.pc,H22.sp,rfl,rfl⟩)
  have cond23 : ConditionHolds .CS s23.pstate = decide (a.keys.length ≤ j) := by
    change ConditionHolds _ (AddWithCarry64 (get s22 8) (~~~(get s22 7)) true).2 = _
    rw [show get s22 8 = _ from rj,show get s22 7 = addr a.keys.length from rfl]
    change (AddWithCarry64 (addr j) (~~~(addr a.keys.length)) true).2.c = _
    rw [subC,addr_exact hq,addr_exact (by omega : j < 2^64)]
  have step23 := single ha.1 H23.mem.loaded H23.running H23.pc (by unfold lengthOf;decide)
    (.bCond .CS 140) rfl rfl rfl (condBranch e.prog s23 _ 140 _ cond23) (Event.mk.injEq .. |>.mpr ⟨H23.pc,H23.sp,rfl,rfl⟩)
  refine thenRun step21 (thenRun step22 (thenRun step23 (?_)))
  by_cases choice : a.keys.length ≤ j
  · rw [ite_eq_left choice] at ih
    rw [decide_eq_true choice]
    exact ih _ (H23.jump 140 rfl) mem rp ro
  rw [ite_eq_right choice] at ih
  rw [decide_eq_false choice]
  exact ih _ H23.follow mem rp rn rj rq rb rw ro

private theorem play_loadKey (ha : admitted e m a) (_he : Entry m a) {p n j u : Nat} {l : List Block}
    (cell : Input a (a.indices+8*j)) (readU : u64At m (a.indices+8*j) = u)
    (ih : Follow e m a l (.keyWord p n j u 0))
    : Follow e m a (.loadKey j::l) (.loadKey p n j) := by
  intro s24 H24 mem rp rn rj rq rb rw ro
  let s25 := (put s24 9 (addr (8*j))).advancePC
  obtain ⟨step24,H25⟩ := logicalStep ha (s := s24) H24 9 (addr (8*j))
    (by decide) (by unfold lengthOf;decide) (lsl 9 8 3) rfl (by
      rw [lantern_seen_size.lslStep _ _ _ _ _ (by decide) (by decide)]
      change (put s24 9 (get s24 8 <<< 3)).advancePC = _
      rw [rj,scale])
    (Event.mk.injEq .. |>.mpr ⟨H24.pc,H24.sp,rfl,rfl⟩) rfl rfl
  let s26 := (put s25 9 (addr (a.indices+8*j))).advancePC
  obtain ⟨step25,H26⟩ := logicalStep ha (s := s25) H25 9 (addr (a.indices+8*j))
    (by decide) (by unfold lengthOf;decide) (regOp .ADD (r 9) (r 2) (r 9)) rfl (by
      rw [addRegStep,show get s25 2 = _ from rb,show get s25 9 = addr (8*j) from rfl,← BitVec.ofNat_add])
    (Event.mk.injEq .. |>.mpr ⟨H25.pc,H25.sp,rfl,rfl⟩) rfl rfl
  obtain ⟨step26,H27⟩ := readStep ha (s := s26) H26 9 9 0 (a.indices+8*j) (by decide)
    (by unfold lengthOf;decide) rfl (by change addr (a.indices+8*j)+0#64 = _;rw [BitVec.add_zero]) (cell).permit
  have read26 : u64At s26.mem.read8 (a.indices+8*j) = u := by
    change u64At s24.mem.read8 _ = _;rw [mem];exact readU
  rw [read26] at step26 H27
  let s27 := (put s26 9 (addr (u))).advancePC
  let s28 := (put s27 9 (addr (128*u))).advancePC
  obtain ⟨step27,H28⟩ := logicalStep ha (s := s27) H27 9 (addr (128*u))
    (by decide) (by unfold lengthOf;decide) (lsl 9 9 7) rfl (by
      rw [lantern_seen_size.lslStep _ _ _ _ _ (by decide) (by decide)]
      change (put s27 9 (addr u <<< 7)).advancePC = _
      rw [scale])
    (Event.mk.injEq .. |>.mpr ⟨H27.pc,H27.sp,rfl,rfl⟩) rfl rfl
  let s29 := (put s28 9 (addr (a.validators+128*u))).advancePC
  obtain ⟨step28,H29⟩ := logicalStep ha (s := s28) H28 9 (addr (a.validators+128*u))
    (by decide) (by unfold lengthOf;decide) (regOp .ADD (r 9) (r 3) (r 9)) rfl (by
      rw [addRegStep,show get s28 3 = _ from rw,show get s28 9 = addr (128*u) from rfl,← BitVec.ofNat_add])
    (Event.mk.injEq .. |>.mpr ⟨H28.pc,H28.sp,rfl,rfl⟩) rfl rfl
  let s30 := (put s29 10 (addr 48)).advancePC
  obtain ⟨step29,H30⟩ := logicalStep ha (s := s29) H29 10 (addr 48)
    (by decide) (by unfold lengthOf;decide) (movZ 10 48) rfl (by
      rw [movZStep];rfl)
    (Event.mk.injEq .. |>.mpr ⟨H29.pc,H29.sp,rfl,rfl⟩) rfl rfl
  let s31 := (put s30 10 (addr (48*j))).advancePC
  obtain ⟨step30,H31⟩ := logicalStep ha (s := s30) H30 10 (addr (48*j))
    (by decide) (by unfold lengthOf;decide) (.dataProc3 .W64 .MADD (r 10) (r 8) (r 10) .xzr) rfl (by
      change (put s30 10 (0#64 + get s30 8 * addr 48)).advancePC = _
      rw [BitVec.zero_add,show get s30 8 = _ from rj,← BitVec.ofNat_mul,Nat.mul_comm j])
    (Event.mk.injEq .. |>.mpr ⟨H30.pc,H30.sp,rfl,rfl⟩) rfl rfl
  let s32 := (put s31 10 (addr (p+48*j))).advancePC
  obtain ⟨step31,H32⟩ := logicalStep ha (s := s31) H31 10 (addr (p+48*j))
    (by decide) (by unfold lengthOf;decide) (regOp .ADD (r 10) (r 0) (r 10)) rfl (by
      rw [addRegStep,show get s31 0 = _ from rp,show get s31 10 = addr (48*j) from rfl,← BitVec.ofNat_add])
    (Event.mk.injEq .. |>.mpr ⟨H31.pc,H31.sp,rfl,rfl⟩) rfl rfl
  exact thenRun step24 (thenRun step25 (thenRun step26 (thenRun step27 (thenRun step28 (thenRun step29 (thenRun step30 (thenRun step31 (ih s32 H32 mem rp rn rj rfl rfl rq rb rw ro))))))))
private theorem play_key0 (ha : admitted e m a) (_he : Entry m a) {p n j u x y : Nat} {l : List Block}
    (left : Input a (p+48*j+(168+8*0))) (right : Input a (a.validators+128*u+8*0))
    (rx : u64At m (p+48*j+(168+8*0)) = x) (ry : u64At m (a.validators+128*u+8*0) = y)
    (ih : Follow e m a l (if x ≠ y then .skip p n else .keyWord p n j u 1))
    : Follow e m a (.keyWord p j u 0::l) (.keyWord p n j u 0) := by
  intro s32 H32 mem rp rn rj ru rv rq rb rw ro
  have hx : x < 2^64 := rx ▸ SeenSize.u64At_lt m (p+48*j+(168+8*0))
  have hy : y < 2^64 := ry ▸ SeenSize.u64At_lt m (a.validators+128*u+8*0)
  obtain ⟨step32,H33⟩ := readStep ha (s := s32) H32 11 10 168 (p+48*j+(168+8*0)) (by decide)
    (by unfold lengthOf;decide) rfl (by rw [rv,← BitVec.ofNat_add]) (left).permit
  have read32 : u64At s32.mem.read8 (p+48*j+(168+8*0)) = x := by
    rw [mem];exact rx
  rw [read32] at step32 H33
  let s33 := (put s32 11 (addr (x))).advancePC
  obtain ⟨step33,H34⟩ := readStep ha (s := s33) H33 12 9 0 (a.validators+128*u+8*0) (by decide)
    (by unfold lengthOf;decide) rfl (by rw [show get s33 9 = _ from ru,← BitVec.ofNat_add]) (right).permit
  have read33 : u64At s33.mem.read8 (a.validators+128*u+8*0) = y := by
    change u64At s32.mem.read8 _ = _;rw [mem];exact ry
  rw [read33] at step33 H34
  let s34 := (put s33 12 (addr (y))).advancePC
  let s35 := (s34.setPState (AddWithCarry64 (get s34 11) (~~~(get s34 12)) true).2).advancePC
  have H35 := H34.flags (AddWithCarry64 (get s34 11) (~~~(get s34 12)) true).2
  have step34 : Fragment e s34 s35 (quiet e 34) :=
    single ha.1 H34.mem.loaded H34.running H34.pc (by unfold lengthOf;decide)
    (regOp .SUBS .xzr (r 11) (r 12)) rfl rfl rfl (cmpStep _ _ _ _) (Event.mk.injEq .. |>.mpr ⟨H34.pc,H34.sp,rfl,rfl⟩)
  have cond35 : ConditionHolds .NE s35.pstate = decide (x ≠ y) := by
    change ConditionHolds _ (AddWithCarry64 (get s34 11) (~~~(get s34 12)) true).2 = _
    exact compareNE hx hy
  have step35 := single ha.1 H35.mem.loaded H35.running H35.pc (by unfold lengthOf;decide)
    (.bCond .NE 108) rfl rfl rfl (condBranch e.prog s35 _ 108 _ cond35) (Event.mk.injEq .. |>.mpr ⟨H35.pc,H35.sp,rfl,rfl⟩)
  refine thenRun step32 (thenRun step33 (thenRun step34 (thenRun step35 (?_))))
  by_cases choice : x ≠ y
  · rw [ite_eq_left choice] at ih
    rw [decide_eq_true choice]
    exact ih _ (H35.jump 108 rfl) mem rp rn rq rb rw ro
  rw [ite_eq_right choice] at ih
  rw [decide_eq_false choice]
  exact ih _ H35.follow mem rp rn rj ru rv rq rb rw ro

private theorem play_key1 (ha : admitted e m a) (_he : Entry m a) {p n j u x y : Nat} {l : List Block}
    (left : Input a (p+48*j+(168+8*1))) (right : Input a (a.validators+128*u+8*1))
    (rx : u64At m (p+48*j+(168+8*1)) = x) (ry : u64At m (a.validators+128*u+8*1) = y)
    (ih : Follow e m a l (if x ≠ y then .skip p n else .keyWord p n j u 2))
    : Follow e m a (.keyWord p j u 1::l) (.keyWord p n j u 1) := by
  intro s36 H36 mem rp rn rj ru rv rq rb rw ro
  have hx : x < 2^64 := rx ▸ SeenSize.u64At_lt m (p+48*j+(168+8*1))
  have hy : y < 2^64 := ry ▸ SeenSize.u64At_lt m (a.validators+128*u+8*1)
  obtain ⟨step36,H37⟩ := readStep ha (s := s36) H36 11 10 176 (p+48*j+(168+8*1)) (by decide)
    (by unfold lengthOf;decide) rfl (by rw [rv,← BitVec.ofNat_add]) (left).permit
  have read36 : u64At s36.mem.read8 (p+48*j+(168+8*1)) = x := by
    rw [mem];exact rx
  rw [read36] at step36 H37
  let s37 := (put s36 11 (addr (x))).advancePC
  obtain ⟨step37,H38⟩ := readStep ha (s := s37) H37 12 9 8 (a.validators+128*u+8*1) (by decide)
    (by unfold lengthOf;decide) rfl (by rw [show get s37 9 = _ from ru,← BitVec.ofNat_add]) (right).permit
  have read37 : u64At s37.mem.read8 (a.validators+128*u+8*1) = y := by
    change u64At s36.mem.read8 _ = _;rw [mem];exact ry
  rw [read37] at step37 H38
  let s38 := (put s37 12 (addr (y))).advancePC
  let s39 := (s38.setPState (AddWithCarry64 (get s38 11) (~~~(get s38 12)) true).2).advancePC
  have H39 := H38.flags (AddWithCarry64 (get s38 11) (~~~(get s38 12)) true).2
  have step38 : Fragment e s38 s39 (quiet e 38) :=
    single ha.1 H38.mem.loaded H38.running H38.pc (by unfold lengthOf;decide)
    (regOp .SUBS .xzr (r 11) (r 12)) rfl rfl rfl (cmpStep _ _ _ _) (Event.mk.injEq .. |>.mpr ⟨H38.pc,H38.sp,rfl,rfl⟩)
  have cond39 : ConditionHolds .NE s39.pstate = decide (x ≠ y) := by
    change ConditionHolds _ (AddWithCarry64 (get s38 11) (~~~(get s38 12)) true).2 = _
    exact compareNE hx hy
  have step39 := single ha.1 H39.mem.loaded H39.running H39.pc (by unfold lengthOf;decide)
    (.bCond .NE 92) rfl rfl rfl (condBranch e.prog s39 _ 92 _ cond39) (Event.mk.injEq .. |>.mpr ⟨H39.pc,H39.sp,rfl,rfl⟩)
  refine thenRun step36 (thenRun step37 (thenRun step38 (thenRun step39 (?_))))
  by_cases choice : x ≠ y
  · rw [ite_eq_left choice] at ih
    rw [decide_eq_true choice]
    exact ih _ (H39.jump 92 rfl) mem rp rn rq rb rw ro
  rw [ite_eq_right choice] at ih
  rw [decide_eq_false choice]
  exact ih _ H39.follow mem rp rn rj ru rv rq rb rw ro

private theorem play_key2 (ha : admitted e m a) (_he : Entry m a) {p n j u x y : Nat} {l : List Block}
    (left : Input a (p+48*j+(168+8*2))) (right : Input a (a.validators+128*u+8*2))
    (rx : u64At m (p+48*j+(168+8*2)) = x) (ry : u64At m (a.validators+128*u+8*2) = y)
    (ih : Follow e m a l (if x ≠ y then .skip p n else .keyWord p n j u 3))
    : Follow e m a (.keyWord p j u 2::l) (.keyWord p n j u 2) := by
  intro s40 H40 mem rp rn rj ru rv rq rb rw ro
  have hx : x < 2^64 := rx ▸ SeenSize.u64At_lt m (p+48*j+(168+8*2))
  have hy : y < 2^64 := ry ▸ SeenSize.u64At_lt m (a.validators+128*u+8*2)
  obtain ⟨step40,H41⟩ := readStep ha (s := s40) H40 11 10 184 (p+48*j+(168+8*2)) (by decide)
    (by unfold lengthOf;decide) rfl (by rw [rv,← BitVec.ofNat_add]) (left).permit
  have read40 : u64At s40.mem.read8 (p+48*j+(168+8*2)) = x := by
    rw [mem];exact rx
  rw [read40] at step40 H41
  let s41 := (put s40 11 (addr (x))).advancePC
  obtain ⟨step41,H42⟩ := readStep ha (s := s41) H41 12 9 16 (a.validators+128*u+8*2) (by decide)
    (by unfold lengthOf;decide) rfl (by rw [show get s41 9 = _ from ru,← BitVec.ofNat_add]) (right).permit
  have read41 : u64At s41.mem.read8 (a.validators+128*u+8*2) = y := by
    change u64At s40.mem.read8 _ = _;rw [mem];exact ry
  rw [read41] at step41 H42
  let s42 := (put s41 12 (addr (y))).advancePC
  let s43 := (s42.setPState (AddWithCarry64 (get s42 11) (~~~(get s42 12)) true).2).advancePC
  have H43 := H42.flags (AddWithCarry64 (get s42 11) (~~~(get s42 12)) true).2
  have step42 : Fragment e s42 s43 (quiet e 42) :=
    single ha.1 H42.mem.loaded H42.running H42.pc (by unfold lengthOf;decide)
    (regOp .SUBS .xzr (r 11) (r 12)) rfl rfl rfl (cmpStep _ _ _ _) (Event.mk.injEq .. |>.mpr ⟨H42.pc,H42.sp,rfl,rfl⟩)
  have cond43 : ConditionHolds .NE s43.pstate = decide (x ≠ y) := by
    change ConditionHolds _ (AddWithCarry64 (get s42 11) (~~~(get s42 12)) true).2 = _
    exact compareNE hx hy
  have step43 := single ha.1 H43.mem.loaded H43.running H43.pc (by unfold lengthOf;decide)
    (.bCond .NE 76) rfl rfl rfl (condBranch e.prog s43 _ 76 _ cond43) (Event.mk.injEq .. |>.mpr ⟨H43.pc,H43.sp,rfl,rfl⟩)
  refine thenRun step40 (thenRun step41 (thenRun step42 (thenRun step43 (?_))))
  by_cases choice : x ≠ y
  · rw [ite_eq_left choice] at ih
    rw [decide_eq_true choice]
    exact ih _ (H43.jump 76 rfl) mem rp rn rq rb rw ro
  rw [ite_eq_right choice] at ih
  rw [decide_eq_false choice]
  exact ih _ H43.follow mem rp rn rj ru rv rq rb rw ro

private theorem play_key3 (ha : admitted e m a) (_he : Entry m a) {p n j u x y : Nat} {l : List Block}
    (left : Input a (p+48*j+(168+8*3))) (right : Input a (a.validators+128*u+8*3))
    (rx : u64At m (p+48*j+(168+8*3)) = x) (ry : u64At m (a.validators+128*u+8*3) = y)
    (ih : Follow e m a l (if x ≠ y then .skip p n else .keyWord p n j u 4))
    : Follow e m a (.keyWord p j u 3::l) (.keyWord p n j u 3) := by
  intro s44 H44 mem rp rn rj ru rv rq rb rw ro
  have hx : x < 2^64 := rx ▸ SeenSize.u64At_lt m (p+48*j+(168+8*3))
  have hy : y < 2^64 := ry ▸ SeenSize.u64At_lt m (a.validators+128*u+8*3)
  obtain ⟨step44,H45⟩ := readStep ha (s := s44) H44 11 10 192 (p+48*j+(168+8*3)) (by decide)
    (by unfold lengthOf;decide) rfl (by rw [rv,← BitVec.ofNat_add]) (left).permit
  have read44 : u64At s44.mem.read8 (p+48*j+(168+8*3)) = x := by
    rw [mem];exact rx
  rw [read44] at step44 H45
  let s45 := (put s44 11 (addr (x))).advancePC
  obtain ⟨step45,H46⟩ := readStep ha (s := s45) H45 12 9 24 (a.validators+128*u+8*3) (by decide)
    (by unfold lengthOf;decide) rfl (by rw [show get s45 9 = _ from ru,← BitVec.ofNat_add]) (right).permit
  have read45 : u64At s45.mem.read8 (a.validators+128*u+8*3) = y := by
    change u64At s44.mem.read8 _ = _;rw [mem];exact ry
  rw [read45] at step45 H46
  let s46 := (put s45 12 (addr (y))).advancePC
  let s47 := (s46.setPState (AddWithCarry64 (get s46 11) (~~~(get s46 12)) true).2).advancePC
  have H47 := H46.flags (AddWithCarry64 (get s46 11) (~~~(get s46 12)) true).2
  have step46 : Fragment e s46 s47 (quiet e 46) :=
    single ha.1 H46.mem.loaded H46.running H46.pc (by unfold lengthOf;decide)
    (regOp .SUBS .xzr (r 11) (r 12)) rfl rfl rfl (cmpStep _ _ _ _) (Event.mk.injEq .. |>.mpr ⟨H46.pc,H46.sp,rfl,rfl⟩)
  have cond47 : ConditionHolds .NE s47.pstate = decide (x ≠ y) := by
    change ConditionHolds _ (AddWithCarry64 (get s46 11) (~~~(get s46 12)) true).2 = _
    exact compareNE hx hy
  have step47 := single ha.1 H47.mem.loaded H47.running H47.pc (by unfold lengthOf;decide)
    (.bCond .NE 60) rfl rfl rfl (condBranch e.prog s47 _ 60 _ cond47) (Event.mk.injEq .. |>.mpr ⟨H47.pc,H47.sp,rfl,rfl⟩)
  refine thenRun step44 (thenRun step45 (thenRun step46 (thenRun step47 (?_))))
  by_cases choice : x ≠ y
  · rw [ite_eq_left choice] at ih
    rw [decide_eq_true choice]
    exact ih _ (H47.jump 60 rfl) mem rp rn rq rb rw ro
  rw [ite_eq_right choice] at ih
  rw [decide_eq_false choice]
  exact ih _ H47.follow mem rp rn rj ru rv rq rb rw ro

private theorem play_key4 (ha : admitted e m a) (_he : Entry m a) {p n j u x y : Nat} {l : List Block}
    (left : Input a (p+48*j+(168+8*4))) (right : Input a (a.validators+128*u+8*4))
    (rx : u64At m (p+48*j+(168+8*4)) = x) (ry : u64At m (a.validators+128*u+8*4) = y)
    (ih : Follow e m a l (if x ≠ y then .skip p n else .keyWord p n j u 5))
    : Follow e m a (.keyWord p j u 4::l) (.keyWord p n j u 4) := by
  intro s48 H48 mem rp rn rj ru rv rq rb rw ro
  have hx : x < 2^64 := rx ▸ SeenSize.u64At_lt m (p+48*j+(168+8*4))
  have hy : y < 2^64 := ry ▸ SeenSize.u64At_lt m (a.validators+128*u+8*4)
  obtain ⟨step48,H49⟩ := readStep ha (s := s48) H48 11 10 200 (p+48*j+(168+8*4)) (by decide)
    (by unfold lengthOf;decide) rfl (by rw [rv,← BitVec.ofNat_add]) (left).permit
  have read48 : u64At s48.mem.read8 (p+48*j+(168+8*4)) = x := by
    rw [mem];exact rx
  rw [read48] at step48 H49
  let s49 := (put s48 11 (addr (x))).advancePC
  obtain ⟨step49,H50⟩ := readStep ha (s := s49) H49 12 9 32 (a.validators+128*u+8*4) (by decide)
    (by unfold lengthOf;decide) rfl (by rw [show get s49 9 = _ from ru,← BitVec.ofNat_add]) (right).permit
  have read49 : u64At s49.mem.read8 (a.validators+128*u+8*4) = y := by
    change u64At s48.mem.read8 _ = _;rw [mem];exact ry
  rw [read49] at step49 H50
  let s50 := (put s49 12 (addr (y))).advancePC
  let s51 := (s50.setPState (AddWithCarry64 (get s50 11) (~~~(get s50 12)) true).2).advancePC
  have H51 := H50.flags (AddWithCarry64 (get s50 11) (~~~(get s50 12)) true).2
  have step50 : Fragment e s50 s51 (quiet e 50) :=
    single ha.1 H50.mem.loaded H50.running H50.pc (by unfold lengthOf;decide)
    (regOp .SUBS .xzr (r 11) (r 12)) rfl rfl rfl (cmpStep _ _ _ _) (Event.mk.injEq .. |>.mpr ⟨H50.pc,H50.sp,rfl,rfl⟩)
  have cond51 : ConditionHolds .NE s51.pstate = decide (x ≠ y) := by
    change ConditionHolds _ (AddWithCarry64 (get s50 11) (~~~(get s50 12)) true).2 = _
    exact compareNE hx hy
  have step51 := single ha.1 H51.mem.loaded H51.running H51.pc (by unfold lengthOf;decide)
    (.bCond .NE 44) rfl rfl rfl (condBranch e.prog s51 _ 44 _ cond51) (Event.mk.injEq .. |>.mpr ⟨H51.pc,H51.sp,rfl,rfl⟩)
  refine thenRun step48 (thenRun step49 (thenRun step50 (thenRun step51 (?_))))
  by_cases choice : x ≠ y
  · rw [ite_eq_left choice] at ih
    rw [decide_eq_true choice]
    exact ih _ (H51.jump 44 rfl) mem rp rn rq rb rw ro
  rw [ite_eq_right choice] at ih
  rw [decide_eq_false choice]
  exact ih _ H51.follow mem rp rn rj ru rv rq rb rw ro

private theorem play_key5 (ha : admitted e m a) (_he : Entry m a) {p n j u x y : Nat} {l : List Block}
    (left : Input a (p+48*j+(168+8*5))) (right : Input a (a.validators+128*u+8*5))
    (rx : u64At m (p+48*j+(168+8*5)) = x) (ry : u64At m (a.validators+128*u+8*5) = y)
    (ih : Follow e m a l (if x ≠ y then .skip p n else .nextKey p n j))
    : Follow e m a (.keyWord p j u 5::l) (.keyWord p n j u 5) := by
  intro s52 H52 mem rp rn rj ru rv rq rb rw ro
  have hx : x < 2^64 := rx ▸ SeenSize.u64At_lt m (p+48*j+(168+8*5))
  have hy : y < 2^64 := ry ▸ SeenSize.u64At_lt m (a.validators+128*u+8*5)
  obtain ⟨step52,H53⟩ := readStep ha (s := s52) H52 11 10 208 (p+48*j+(168+8*5)) (by decide)
    (by unfold lengthOf;decide) rfl (by rw [rv,← BitVec.ofNat_add]) (left).permit
  have read52 : u64At s52.mem.read8 (p+48*j+(168+8*5)) = x := by
    rw [mem];exact rx
  rw [read52] at step52 H53
  let s53 := (put s52 11 (addr (x))).advancePC
  obtain ⟨step53,H54⟩ := readStep ha (s := s53) H53 12 9 40 (a.validators+128*u+8*5) (by decide)
    (by unfold lengthOf;decide) rfl (by rw [show get s53 9 = _ from ru,← BitVec.ofNat_add]) (right).permit
  have read53 : u64At s53.mem.read8 (a.validators+128*u+8*5) = y := by
    change u64At s52.mem.read8 _ = _;rw [mem];exact ry
  rw [read53] at step53 H54
  let s54 := (put s53 12 (addr (y))).advancePC
  let s55 := (s54.setPState (AddWithCarry64 (get s54 11) (~~~(get s54 12)) true).2).advancePC
  have H55 := H54.flags (AddWithCarry64 (get s54 11) (~~~(get s54 12)) true).2
  have step54 : Fragment e s54 s55 (quiet e 54) :=
    single ha.1 H54.mem.loaded H54.running H54.pc (by unfold lengthOf;decide)
    (regOp .SUBS .xzr (r 11) (r 12)) rfl rfl rfl (cmpStep _ _ _ _) (Event.mk.injEq .. |>.mpr ⟨H54.pc,H54.sp,rfl,rfl⟩)
  have cond55 : ConditionHolds .NE s55.pstate = decide (x ≠ y) := by
    change ConditionHolds _ (AddWithCarry64 (get s54 11) (~~~(get s54 12)) true).2 = _
    exact compareNE hx hy
  have step55 := single ha.1 H55.mem.loaded H55.running H55.pc (by unfold lengthOf;decide)
    (.bCond .NE 28) rfl rfl rfl (condBranch e.prog s55 _ 28 _ cond55) (Event.mk.injEq .. |>.mpr ⟨H55.pc,H55.sp,rfl,rfl⟩)
  refine thenRun step52 (thenRun step53 (thenRun step54 (thenRun step55 (?_))))
  by_cases choice : x ≠ y
  · rw [ite_eq_left choice] at ih
    rw [decide_eq_true choice]
    exact ih _ (H55.jump 28 rfl) mem rp rn rq rb rw ro
  rw [ite_eq_right choice] at ih
  rw [decide_eq_false choice]
  exact ih _ H55.follow mem rp rn rj rq rb rw ro

private theorem play_nextKey (ha : admitted e m a) (_he : Entry m a) {p n j : Nat} {l : List Block}
    (ih : Follow e m a l (.testKey p n (j+1)))
    : Follow e m a (.nextKey::l) (.nextKey p n j) := by
  intro s56 H56 mem rp rn rj rq rb rw ro
  let s57 := (put s56 8 (addr (j+1))).advancePC
  obtain ⟨step56,H57⟩ := logicalStep ha (s := s56) H56 8 (addr (j+1))
    (by decide) (by unfold lengthOf;decide) (immOp .ADD 8 8 1) rfl (by
      rw [immAdd,rj];change (put s56 8 (addr j+addr 1)).advancePC = _;rw [← BitVec.ofNat_add])
    (Event.mk.injEq .. |>.mpr ⟨H56.pc,H56.sp,rfl,rfl⟩) rfl rfl
  have step57 : Fragment e s57 (s57.setPC (s57.pc + (-144))) (quiet e 57) :=
    single ha.1 H57.mem.loaded H57.running H57.pc (by unfold lengthOf;decide)
    (.b (-144)) rfl rfl rfl (by simp only [Program.evalInst,execInstWithSvc]) (Event.mk.injEq .. |>.mpr ⟨H57.pc,H57.sp,rfl,rfl⟩)
  exact thenRun step56 (thenRun step57 (ih _ (H57.jump (-144) rfl) mem rp rn rfl rq rb rw ro))
private theorem play_skip (ha : admitted e m a) (_he : Entry m a) {p n k : Nat} {l : List Block}
    (cell : Input a (p+8)) (readK : u64At m (p+8) = k) (le : 168+48*k ≤ n)
    (ih : Follow e m a l (.test (p+(168+48*k)) (n-(168+48*k))))
    : Follow e m a (.skip p::l) (.skip p n) := by
  intro s62 H62 mem rp rn rq rb rw ro
  obtain ⟨step62,H63⟩ := readStep ha (s := s62) H62 6 0 8 (p+8) (by decide)
    (by unfold lengthOf;decide) rfl (by rw [rp,← BitVec.ofNat_add]) (cell).permit
  have read62 : u64At s62.mem.read8 (p+8) = k := by
    rw [mem];exact readK
  rw [read62] at step62 H63
  let s63 := (put s62 6 (addr (k))).advancePC
  let s64 := (put s63 7 (addr 48)).advancePC
  obtain ⟨step63,H64⟩ := logicalStep ha (s := s63) H63 7 (addr 48)
    (by decide) (by unfold lengthOf;decide) (movZ 7 48) rfl (by
      rw [movZStep];rfl)
    (Event.mk.injEq .. |>.mpr ⟨H63.pc,H63.sp,rfl,rfl⟩) rfl rfl
  let s65 := (put s64 7 (addr (48*k))).advancePC
  obtain ⟨step64,H65⟩ := logicalStep ha (s := s64) H64 7 (addr (48*k))
    (by decide) (by unfold lengthOf;decide) (.dataProc3 .W64 .MADD (r 7) (r 6) (r 7) .xzr) rfl (by
      change (put s64 7 (0#64 + addr k * addr 48)).advancePC = _
      rw [BitVec.zero_add,← BitVec.ofNat_mul,Nat.mul_comm k])
    (Event.mk.injEq .. |>.mpr ⟨H64.pc,H64.sp,rfl,rfl⟩) rfl rfl
  let s66 := (put s65 7 (addr (168+48*k))).advancePC
  obtain ⟨step65,H66⟩ := logicalStep ha (s := s65) H65 7 (addr (168+48*k))
    (by decide) (by unfold lengthOf;decide) (immOp .ADD 7 7 168) rfl (by
      rw [immAdd];change (put s65 7 (addr (48*k)+addr 168)).advancePC = _;rw [← BitVec.ofNat_add,Nat.add_comm (48*k)])
    (Event.mk.injEq .. |>.mpr ⟨H65.pc,H65.sp,rfl,rfl⟩) rfl rfl
  let s67 := (put s66 0 (addr (p+(168+48*k)))).advancePC
  obtain ⟨step66,H67⟩ := logicalStep ha (s := s66) H66 0 (addr (p+(168+48*k)))
    (by decide) (by unfold lengthOf;decide) (regOp .ADD (r 0) (r 0) (r 7)) rfl (by
      rw [addRegStep,show get s66 0 = _ from rp,show get s66 7 = addr (168+48*k) from rfl,← BitVec.ofNat_add])
    (Event.mk.injEq .. |>.mpr ⟨H66.pc,H66.sp,rfl,rfl⟩) rfl rfl
  let s68 := (put s67 5 (addr (n-(168+48*k)))).advancePC
  obtain ⟨step67,H68⟩ := logicalStep ha (s := s67) H67 5 (addr (n-(168+48*k)))
    (by decide) (by unfold lengthOf;decide) (regOp .SUB (r 5) (r 5) (r 7)) rfl (by
      rw [subRegStep,show get s67 5 = _ from rn,show get s67 7 = addr (168+48*k) from rfl,removeSize le])
    (Event.mk.injEq .. |>.mpr ⟨H67.pc,H67.sp,rfl,rfl⟩) rfl rfl
  have step68 : Fragment e s68 (s68.setPC (s68.pc + (-264))) (quiet e 68) :=
    single ha.1 H68.mem.loaded H68.running H68.pc (by unfold lengthOf;decide)
    (.b (-264)) rfl rfl rfl (by simp only [Program.evalInst,execInstWithSvc]) (Event.mk.injEq .. |>.mpr ⟨H68.pc,H68.sp,rfl,rfl⟩)
  exact thenRun step62 (thenRun step63 (thenRun step64 (thenRun step65 (thenRun step66 (thenRun step67 (thenRun step68 (ih _ (H68.jump (-264) rfl) mem rfl rfl rq rb rw ro)))))))
private theorem play_hit (ha : admitted e m a) (he : Entry m a) {p v : Nat}
    (cell : Input a p) (readV : u64At m p = v) (ans : v = SigFindIndexed.ref m a)
    : Follow e m a ([.hit p]) (.hit p) := by
  intro s58 H58 mem rp ro
  have hv : v < 2^64 := readV ▸ SeenSize.u64At_lt m p
  obtain ⟨step58,H59⟩ := readStep ha (s := s58) H58 6 0 0 (p) (by decide)
    (by unfold lengthOf;decide) rfl (by rw [rp,← BitVec.ofNat_add];rfl) (cell).permit
  have read58 : u64At s58.mem.read8 (p) = v := by
    rw [mem];exact readV
  rw [read58] at step58 H59
  let s59 := (put s58 6 (addr (v))).advancePC
  have W59 : Output a (a.out) := outputCell he
  obtain ⟨s60,step59,H60,w59,regs60⟩ := storeNext ha (s := s59) H59 (r 6) 4 0 (a.out)
    (v) (by unfold lengthOf;decide) rfl (by rw [show get s59 4 = _ from ro,← BitVec.ofNat_add];rfl) (rfl) (hv) W59.fit W59.allow
  exact thenRun step58 (thenRun step59 (finish60 ha s60 H60 (complete mem ans w59)))
private theorem play_miss (ha : admitted e m a) (he : Entry m a)
    (ans : missing = SigFindIndexed.ref m a)
    : Follow e m a ([.miss]) (.miss) := by
  intro s69 H69 mem ro
  let s70 := (put s69 6 (addr missing)).advancePC
  obtain ⟨step69,H70⟩ := logicalStep ha (s := s69) H69 6 (addr missing)
    (by decide) (by unfold lengthOf;decide) (.moveWide .W64 .MOVN (r 6) 0 0) rfl (by
      simp [Program.evalInst,execInstWithSvc,State.writeReg,missing] <;> rfl)
    (Event.mk.injEq .. |>.mpr ⟨H69.pc,H69.sp,rfl,rfl⟩) rfl rfl
  have W70 : Output a (a.out) := outputCell he
  obtain ⟨s71,step70,H71,w70,regs71⟩ := storeNext ha (s := s70) H70 (r 6) 4 0 (a.out)
    (missing) (by unfold lengthOf;decide) rfl (by rw [show get s70 4 = _ from ro,← BitVec.ofNat_add];rfl) (rfl) (by decide) W70.fit W70.allow
  exact thenRun step69 (thenRun step70 (finish71 ha s71 H71 (complete mem ans w70)))
private theorem replay (ha : admitted e m a) (he : Entry m a) {st : Stage} {l : List Block}
    (h : Legal m a st l) : Follow e m a l st := by
  induction h with
  | start _ ih => exact play_start ha he ih
  | test bound _ ih => exact play_test ha he bound ih
  | count cell readK _ ih => exact play_count ha he cell readK ih
  | valid cell readV _ ih => exact play_valid ha he cell readV ih
  | reset _ ih => exact play_reset ha he ih
  | pair left right rx ry _ ih => exact play_pair ha he left right rx ry ih
  | bump le _ ih => exact play_bump ha he le ih
  | beginKeys _ ih => exact play_beginKeys ha he ih
  | testKey le _ ih => exact play_testKey ha he le ih
  | loadKey cell readU _ ih => exact play_loadKey ha he cell readU ih
  | @keyWord p n j u d x y l small left right rx ry _ ih =>
    have six : d = 0 ∨ d = 1 ∨ d = 2 ∨ d = 3 ∨ d = 4 ∨ d = 5 := by omega
    rcases six with rfl|rfl|rfl|rfl|rfl|rfl
    · exact play_key0 ha he left right rx ry ih
    · exact play_key1 ha he left right rx ry ih
    · exact play_key2 ha he left right rx ry ih
    · exact play_key3 ha he left right rx ry ih
    · exact play_key4 ha he left right rx ry ih
    · exact play_key5 ha he left right rx ry ih
  | nextKey _ ih => exact play_nextKey ha he ih
  | hit cell readV ans => exact play_hit ha he cell readV ans
  | skip cell readK le _ ih => exact play_skip ha he cell readK le ih
  | miss ans => exact play_miss ha he ans
end

theorem execution (e : Env) (m : Lantern.Reference.Memory) (a : Args)
    (he : Entry m a) (ha : admitted e m a) : Runs e m a e.state (footprint e a) := by
  let s0 := e.state
  have mem : s0.mem.read8 = m := funext ha.2.memory
  have v0 : get s0 0 = addr a.table := ha.2.argRegs 0 (by simp [argsList])
  have v1 : get s0 1 = addr a.query := ha.2.argRegs 1 (by simp [argsList])
  have a2 : get s0 2 = addr a.indices := ha.2.argRegs 2 (by simp [argsList])
  have a3 : get s0 3 = addr a.validators := ha.2.argRegs 3 (by simp [argsList])
  have a4 : get s0 4 = addr a.out := ha.2.argRegs 4 (by simp [argsList])
  have H0 : Ready e a 0 s0 := by
    refine ⟨?_,ha.2.running,⟨ha.2.loaded,fun _ => rfl,fun _ h => h⟩,rfl,rfl,fun _ _ _ => rfl⟩
    unfold s0 pcAt;rw [ha.2.pc,ha.1.offset]

  exact replay ha he (legal he).1 s0 H0 mem v0 v1 a2 a3 a4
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

abbrev ControlTrace := Lantern.Reference.SigFindIndexed.ControlTrace machine controlExecution

theorem controlTrace : ControlTrace := by
  intro e₁ e₂ m₁ m₂ a f₁ f₂ pcs₁ pcs₂ he₁ he₂ ha₁ ha₂ hp _hm ex₁ ex₂
  obtain ⟨_, hw₁, _⟩ := execution e₁ m₁ a he₁ ha₁
  obtain ⟨_, hw₂, _⟩ := execution e₂ m₂ a he₂ ha₂
  obtain ⟨t₁, hx₁, rfl⟩ := ex₁
  obtain ⟨t₂, hx₂, rfl⟩ := ex₂
  rw [(DWalk.unique hx₁ hw₁).2, (DWalk.unique hx₂ hw₂).2]
  exact congrArg (List.map Event.pc) (sameLog (a := a) hp)

private def sampleArgs : Args :=
  ⟨.minimal,0x2000000,0x2002000,0x2010f00,0x2010f80,0x2011000,[],0,[],List.replicate 16 0⟩
private def sampleBase : Lantern.Reference.Address := 0x37b040
private def sampleProg : Program := .ofWords sampleBase (instWords .minimal).toList
private def sampleData (_p : Lantern.Reference.Address) : BitVec 8 :=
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
    regs := ((((RegFile.empty.write 0 (addr sampleArgs.table)).write 1 (addr sampleArgs.query)).write 2 (addr sampleArgs.indices)).write 3 (addr sampleArgs.validators)).write 4 (addr sampleArgs.out)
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
      | (intro k hk; contradiction)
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
      have hw : Within 0x2011000 8 q := hq
      unfold Within at hw
      change 0x37b040 ≤ q.toNat ∧ q.toNat < 0x37b040 + 292 at h
      omega
    · intro q hq
      change 0x3000000 - 0 ≤ q.toNat ∧ q.toNat < 0x3000000 at hq
      omega
    · intro q hq
      change Within 0x2000000 16 q ∨ Within 0x2002000 136 q ∨ Within 0x2010f00 0 q ∨ Within 0x2010f80 0 q at hq
      unfold Within at hq
      exact ((samplePerm) q (by omega)).1
    · intro q hq
      change Writable sampleArgs q at hq
      have hw : Within 0x2011000 8 q := hq
      unfold Within at hw
      exact (samplePerm) q (by omega)

end Lantern.Proofs.ARM64.lantern_sig_find_indexed

namespace Lantern.ARM64.lantern_sig_find_indexed

abbrev machine := Lantern.Proofs.ARM64.lantern_sig_find_indexed.machine
abbrev stepBound := Lantern.Proofs.ARM64.lantern_sig_find_indexed.stepBound

theorem equal : Lantern.Reference.SigFindIndexed.spec.Equal .arm64 stepBound machine :=
  Lantern.Proofs.ARM64.lantern_sig_find_indexed.equal

theorem publicTrace : Lantern.Reference.SigFindIndexed.spec.PublicTrace machine :=
  Lantern.Proofs.ARM64.lantern_sig_find_indexed.publicTrace

theorem nonVacuity : ∃ e m a, Lantern.Reference.SigFindIndexed.spec.entry m a ∧ machine.admissible e m a :=
  Lantern.Proofs.ARM64.lantern_sig_find_indexed.nonVacuity

theorem controlTrace : Lantern.Proofs.ARM64.lantern_sig_find_indexed.ControlTrace :=
  Lantern.Proofs.ARM64.lantern_sig_find_indexed.controlTrace

end Lantern.ARM64.lantern_sig_find_indexed
