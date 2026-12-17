import LanternProofs.ARM64.lantern_node_size.Steps
import LanternReference.EpochReset
import LanternProofs.ARM64.lantern_seen_size.TailOps
import LanternProofs.ARM64.lantern_store_size.Execution
import LanternReference.GetMaxPayloadGasLimit
import LanternProofs.NodeP2pAppend
import LanternModels.ARM64.lantern_node_p2p_appendImage
import LanternProofs.ARM64.lantern_app_store_slot.Loop

namespace Lantern.Proofs.ARM64.lantern_node_p2p_append

open Lantern.Proofs.SeenSize (addr_exact)
open Lantern.Proofs.NodeP2pAppend
open Lantern.Reference.EpochReset (Write)
open Lantern.Proofs.ARM64.lantern_seen_size (lsr lsl add adds cbnz)
open Arm64 Lantern.Contract Lantern.Models Lantern.Models.ARM64
open Lantern.Reference Lantern.Reference.NodeP2pAppend
open Lantern.Proofs.ARM64.Contract Lantern.Proofs.ARM64.Helpers Lantern.Proofs.ARM64.Helpers.Mem
open Lantern.Proofs.ARM64.lantern_app_store_slot
  (r get put load movZ regOp retInst event loadStep movZStep immOp subResult cmpStep subC subZ addRegStep subRegStep retStep
    getPutSame getPutOther getNext getPc pcAt advancePcAt pcForward)

set_option linter.unusedSimpArgs false
set_option maxHeartbeats 3800000
set_option maxRecDepth 6144

private abbrev contract := spec

abbrev stepBound (_ : Lantern.Reference.Memory) (a : Args) := 16+24*a.bytes
abbrev Shape := Preset
abbrev shape (a : Args) := a.preset
def words (_ : Shape) := lantern_node_p2p_append.words0
def lengthOf (_ : Shape) := 32

private abbrev field (dst base : Nat) (off : BitVec 64) : Instr :=
  .ldr .W64 .X64 false (r dst) (.Offset (r base) off)

private abbrev publish (src : Reg) (base : Nat) (off : BitVec 64) : Instr :=
  .str .X64 src (.Offset (r base) off)

def instruction (_ : Shape) : Nat → Instr
  | 0 => field 13 2 16
  | 1 => field 9 2 0
  | 2 => immOp .SUB 9 9 24
  | 3 => regOp .SUB (r 9) (r 9) (r 13)
  | 4 => field 11 1 8
  | 5 => regOp .SUBS .xzr (r 9) (r 11)
  | 6 => .bCond .CC 96
  | 7 => field 10 1 0
  | 8 => movZ 9 0
  | 9 => regOp .SUBS .xzr (r 9) (r 10)
  | 10 => .bCond .EQ 68
  | 11 => regOp .ADD (r 14) (r 0) (r 9)
  | 12 => field 15 14 8
  | 13 => .addSubImm .W64 .SUBS .xzr (r 15) 8 false
  | 14 => .bCond .NE 40
  | 15 => field 11 14 16
  | 16 => immOp .ADD 12 14 16
  | 17 => field 15 12 0
  | 18 => regOp .ADD (r 16) (r 2) (r 13)
  | 19 => publish (r 15) 16 24
  | 20 => immOp .ADD 12 12 8
  | 21 => immOp .ADD 13 13 8
  | 22 => immOp .SUB 11 11 8
  | 23 => .cbz .W64 true (r 11) (-24)
  | 24 => field 15 14 0
  | 25 => regOp .ADD (r 9) (r 9) (r 15)
  | 26 => .b (-68)
  | 27 => publish (r 13) 2 16
  | 28 => movZ 0 0
  | 29 => retInst
  | 30 => movZ 0 1
  | 31 => retInst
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

private theorem finish28 {e : Env} {a : Args} {m : Lantern.Reference.Memory}
    (ha : admitted e m a) (b : State) (h : Ready e a 28 b)
    (ok : Post m a 0 b.mem.read8) : Runs e m a b [quiet e 28, quiet e 29] := by
  have pc := h.pc
  have loaded : e.prog.CodeLoaded b.mem := h.mem.loaded
  let d := (put b 0 0).advancePC
  let f := d.setPC (ret e)
  have pd : d.pc = pcAt e 29 := advancePcAt (s := put b 0 0) pc
  have saved (k : Nat) (lo : 18 ≤ k) (up : k ≤ 30) : get d k = get e.state k := by
    have same : get b k = get b k := rfl
    simp only [d,getNext,getPutOther _ _ _ _ (apartReg lo up (by decide : 0 < 18)),same]
    exact h.saved k lo up
  have last : e.prog.evalInst retInst d = f := by
    rw [retStep,saved 30 (by decide) (by decide)]
    rfl
  have fetched := fetch (s := d) (i := ⟨29,by unfold lengthOf;decide⟩) ha.1 loaded pd
  rw [show instruction (shape a) 29 = retInst by rfl] at fetched
  have done := DWalk.last (s := d) (prog := e.prog) (mkEv := e.mkEvent) h.running
    fetched (by rfl) (by rw [last]; exact h.running)
  have obs : e.mkEvent retInst d = quiet e 29 := by
    rw [ha.1.mkEvent]
    exact Event.mk.injEq .. |>.mpr ⟨pd,h.sp,rfl,rfl⟩
  rw [last,obs] at done

  have third : Fragment e b d (quiet e 28) :=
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
private theorem finish30 {e : Env} {a : Args} {m : Lantern.Reference.Memory}
    (ha : admitted e m a) (b : State) (h : Ready e a 30 b)
    (ok : Post m a 1 b.mem.read8) : Runs e m a b [quiet e 30, quiet e 31] := by
  have pc := h.pc
  have loaded : e.prog.CodeLoaded b.mem := h.mem.loaded
  let d := (put b 0 1).advancePC
  let f := d.setPC (ret e)
  have pd : d.pc = pcAt e 31 := advancePcAt (s := put b 0 1) pc
  have saved (k : Nat) (lo : 18 ≤ k) (up : k ≤ 30) : get d k = get e.state k := by
    have same : get b k = get b k := rfl
    simp only [d,getNext,getPutOther _ _ _ _ (apartReg lo up (by decide : 0 < 18)),same]
    exact h.saved k lo up
  have last : e.prog.evalInst retInst d = f := by
    rw [retStep,saved 30 (by decide) (by decide)]
    rfl
  have fetched := fetch (s := d) (i := ⟨31,by unfold lengthOf;decide⟩) ha.1 loaded pd
  rw [show instruction (shape a) 31 = retInst by rfl] at fetched
  have done := DWalk.last (s := d) (prog := e.prog) (mkEv := e.mkEvent) h.running
    fetched (by rfl) (by rw [last]; exact h.running)
  have obs : e.mkEvent retInst d = quiet e 31 := by
    rw [ha.1.mkEvent]
    exact Event.mk.injEq .. |>.mpr ⟨pd,h.sp,rfl,rfl⟩
  rw [last,obs] at done

  have third : Fragment e b d (quiet e 30) :=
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

private theorem kindCmp (p : Program) (s : State) :
    p.evalInst (.addSubImm .W64 .SUBS .xzr (r 15) 8 false) s =
      (s.setPState (AddWithCarry64 (get s 15) (~~~8) true).2).advancePC := by
  simp [Program.evalInst,execInstWithSvc,evalAddSub,State.readReg,State.writeReg,State.writeReg64]

variable {m : Lantern.Reference.Memory} {a : Args} {e : Env} {i j n : Nat} {tail : List Event}

def carry (e : Env) (m : Lantern.Reference.Memory) (a : Args) (i : Nat) (tail : List Event) :=
  readLog e 24 (atIndex m a i) :: quiet e 25 :: quiet e 26 :: tail

def copyLog (e : Env) (m : Lantern.Reference.Memory) (a : Args) (i : Nat) (tail : List Event) :
    Nat → Nat → List Event
  | _, 0 => tail
  | j, n+1 => readLog e 17 (src m a i j) :: quiet e 18 :: writeLog e 19 (dest m a i j) :: quiet e 20 :: quiet e 21 :: quiet e 22 :: quiet e 23 :: copyLog e m a i tail (j+1) n

def packet (e : Env) (m : Lantern.Reference.Memory) (a : Args) (i : Nat) (tail : List Event) :=
  readLog e 15 (atIndex m a i+16) :: quiet e 16 :: copyLog e m a i tail 0 (pieces m a i)

def classify (e : Env) (m : Lantern.Reference.Memory) (a : Args) (i : Nat) (tail : List Event) :=
  quiet e 11 :: readLog e 12 (atIndex m a i+8) :: quiet e 13 :: quiet e 14 ::
    if kind m a i ≠ 8 then carry e m a i tail else packet e m a i (carry e m a i tail)

def scan (e : Env) (m : Lantern.Reference.Memory) (a : Args) : Nat → Nat → List Event
  | _, 0 => quiet e 9 :: quiet e 10 :: writeLog e 27 (a.out+16) :: quiet e 28 :: quiet e 29 :: []
  | i, n+1 => quiet e 9 :: quiet e 10 :: classify e m a i (scan e m a (i+1) n)

def footprint (e : Env) (m : Lantern.Reference.Memory) (a : Args) :=
  readLog e 0 (a.out+16) :: readLog e 1 (a.out) :: quiet e 2 :: quiet e 3 :: readLog e 4 (a.query+8) :: quiet e 5 :: quiet e 6 ::
    if ¬Enough a then quiet e 30 :: quiet e 31 :: []
    else readLog e 7 (a.query) :: quiet e 8 :: scan e m a 0 (count m a)

private theorem safeCopy {e : Env} {m : Lantern.Reference.Memory} {a : Args}
    (he : Entry m a) (ok : Enough a) {i : Nat} (hi : i < count m a) (k : kind m a i = 8)
    {l : List Event} {fuel : Nat} (h : Safe e a l fuel)
    {j n : Nat} (sum : j+n = pieces m a i) :
    Safe e a (copyLog e m a i l j n) (fuel+7*n) := by
  induction n generalizing j with
  | zero => exact h
  | succ n ih =>
    have hj : j < pieces m a i := by omega
    have rest := ih (j := j+1) (by omega)
    exact (((((((rest.skip 23).skip 22).skip 21).skip 20).io 19 true (dest m a i j) 8 (destCell he ok hi k hj).permit).skip 18).io 17 false (src m a i j) 8 (srcCell he hi k hj).permit).raise (by omega)

private theorem safeScan (e : Env) (m : Lantern.Reference.Memory) (a : Args)
    (he : Entry m a) (ok : Enough a) {i n : Nat} (sum : i+n = count m a) :
    Safe e a (scan e m a i n) (6+24*(a.bytes-position m a i)) := by
  induction n generalizing i with
  | zero =>
    have nil : Safe e a [] 0 := ⟨by simp,rfl,by simp,by simp⟩
    exact (((((nil.skip 29).skip 28).io 27 true (a.out+16) 8 (usedCell he).permit).skip 10).skip 9).raise (by omega)
  | succ n ih =>
    have hi : i < count m a := by omega
    have room := he.room hi
    have minSize := (he.valid hi).1
    have rest := ih (i := i+1) (by omega)
    rw [NodeP2pAppend.next] at rest
    have advance := (((rest.skip 26).skip 25).io 24 false (atIndex m a i) 8 (lengthCell he hi).permit)
    rw [scan,classify]
    by_cases k : kind m a i ≠ 8
    · rw [ite_eq_left k]
      exact ((((((advance.skip 14).skip 13).io 12 false (atIndex m a i+8) 8 (kindCell he hi).permit).skip 11).skip 10).skip 9).raise (by omega)
    rw [ite_eq_right k,packet]
    have k : kind m a i = 8 := Classical.byContradiction k
    have len := (pieceBytes he hi k).2
    have lim := (he.valid hi).2.2 k
    have copied := safeCopy he ok hi k advance (Nat.zero_add (pieces m a i))
    exact ((((((((copied.skip 16).io 15 false (atIndex m a i+16) 8 (innerCell he hi k).permit).skip 14).skip 13).io 12 false (atIndex m a i+8) 8 (kindCell he hi).permit).skip 11).skip 10).skip 9).raise (by omega)

theorem safety (e : Env) (m : Lantern.Reference.Memory) (a : Args) (he : Entry m a) :
    Safe e a (footprint e m a) (stepBound m a) := by
  unfold footprint stepBound
  by_cases bad : ¬Enough a
  · rw [ite_eq_left bad]
    have nil : Safe e a [] 0 := ⟨by simp,rfl,by simp,by simp⟩
    exact (((((((((nil.skip 31).skip 30).skip 6).skip 5).io 4 false (a.query+8) 8 (query he 8 (by decide)).permit).skip 3).skip 2).io 1 false (a.out) 8 (header he 0 (by decide)).permit).io 0 false (a.out+16) 8 (header he 16 (by decide)).permit).raise (by omega)
  rw [ite_eq_right bad]
  have rest := safeScan e m a he (Classical.byContradiction bad) (Nat.zero_add (count m a))
  exact (((((((((rest.skip 8).io 7 false (a.query) 8 (query he 0 (by decide)).permit).skip 6).skip 5).io 4 false (a.query+8) 8 (query he 8 (by decide)).permit).skip 3).skip 2).io 1 false (a.out) 8 (header he 0 (by decide)).permit).io 0 false (a.out+16) 8 (header he 16 (by decide)).permit).raise (by omega)

private def Chain (e : Env) (m : Lantern.Reference.Memory) (a : Args) (i : Nat) (tail : List Event) : Prop :=
  ∀ (s : State), Ready e a 9 s → Copied m s.mem.read8 a (collect m a (i)) →
    get s 0 = addr a.table → get s 2 = addr a.out →
    get s 9 = addr (position m a i) → get s 10 = addr a.bytes →
    get s 13 = addr (usedAt m a (i) 0) →
    Runs e m a s (tail)

private def Resume (e : Env) (m : Lantern.Reference.Memory) (a : Args) (i : Nat) (tail : List Event) : Prop :=
  ∀ (s : State), Ready e a 24 s → Copied m s.mem.read8 a (collect m a (i+1)) →
    get s 0 = addr a.table → get s 2 = addr a.out →
    get s 9 = addr (position m a i) → get s 10 = addr a.bytes →
    get s 13 = addr (usedAt m a (i+1) 0) → get s 14 = addr (atIndex m a i) →
    Runs e m a s (carry e m a i tail)

private theorem resume (ha : admitted e m a) (he : Entry m a) (ok : Enough a)
    (hi : i < count m a) (cont : Chain e m a (i+1) tail) :
    Resume e m a i tail := by
  intro s24 H24 c tab out pos len used cur
  obtain ⟨step24,H25⟩ := readStep ha (s := s24) H24 15 14 0 (atIndex m a i) (by decide)
    (by unfold lengthOf;decide) rfl (by rw [cur,← BitVec.ofNat_add,Nat.add_zero]) (lengthCell he hi).permit
  have read24 : u64At s24.mem.read8 (atIndex m a i) = lengthAt m a i := by
    exact c.load he ok (lengthLe he hi) hi (d := 0) (by have := (he.valid hi).1;omega)
  rw [read24] at step24 H25
  let s25 := (put s24 15 (addr (lengthAt m a i))).advancePC
  let s26 := (put s25 9 (addr (position m a (i+1)))).advancePC
  obtain ⟨step25,H26⟩ := logicalStep ha (s := s25) H25 9 (addr (position m a (i+1)))
    (by decide) (by unfold lengthOf;decide) (regOp .ADD (r 9) (r 9) (r 15)) rfl (by
      rw [addRegStep,show get s25 9 = _ from pos,show get s25 15 = addr (lengthAt m a i) from rfl,← BitVec.ofNat_add,NodeP2pAppend.next])
    (Event.mk.injEq .. |>.mpr ⟨H25.pc,H25.sp,rfl,rfl⟩) rfl rfl
  have step26 : Fragment e s26 (s26.setPC (s26.pc + (-68))) (quiet e 26) :=
    single ha.1 H26.mem.loaded H26.running H26.pc (by unfold lengthOf;decide)
    (.b (-68)) rfl rfl rfl (by rfl) (Event.mk.injEq .. |>.mpr ⟨H26.pc,H26.sp,rfl,rfl⟩)
  exact thenRun step24 (thenRun step25 (thenRun step26 (cont _ (H26.jump (-68) rfl) c tab out rfl len used)))

private theorem copy (ha : admitted e m a) (he : Entry m a) (ok : Enough a)
    (hi : i < count m a) (k : kind m a i = 8) (cont : Resume e m a i tail)
    (n : Nat) (sum : j+(n+1) = pieces m a i)
    (s17 : State) (H17 : Ready e a 17 s17)
    (c : Copied m s17.mem.read8 a (partialWords m a i j))
    (tab : get s17 0 = addr a.table) (out : get s17 2 = addr a.out)
    (pos : get s17 9 = addr (position m a i)) (len : get s17 10 = addr a.bytes)
    (used : get s17 13 = addr (usedAt m a i j)) (cur : get s17 14 = addr (atIndex m a i))
    (ptr : get s17 12 = addr (src m a i j)) (left : get s17 11 = addr (leftBytes m a i j)) :
    Runs e m a s17 (copyLog e m a i (carry e m a i tail) j (n+1)) := by
  induction n using Nat.strongRecOn generalizing j s17 with
  | ind n ih =>
  have hj : j < pieces m a i := by omega
  obtain ⟨step17,H18⟩ := readStep ha (s := s17) H17 15 12 0 (src m a i j) (by decide)
    (by unfold lengthOf;decide) rfl (by rw [ptr,← BitVec.ofNat_add,Nat.add_zero]) (srcCell he hi k hj).permit
  have read17 : u64At s17.mem.read8 (src m a i j) = u64At m (src m a i j) := by
    exact c.source he ok hi k hj
  rw [read17] at step17 H18
  let s18 := (put s17 15 (addr (u64At m (src m a i j)))).advancePC
  let s19 := (put s18 16 (addr (a.out+usedAt m a i j))).advancePC
  obtain ⟨step18,H19⟩ := logicalStep ha (s := s18) H18 16 (addr (a.out+usedAt m a i j))
    (by decide) (by unfold lengthOf;decide) (regOp .ADD (r 16) (r 2) (r 13)) rfl (by
      rw [addRegStep,show get s18 2 = _ from out,show get s18 13 = _ from used,← BitVec.ofNat_add])
    (Event.mk.injEq .. |>.mpr ⟨H18.pc,H18.sp,rfl,rfl⟩) rfl rfl
  have W19 : Output a (dest m a i j) := destCell he ok hi k hj
  obtain ⟨s20,step19,H20,w19,regs20⟩ := storeNext ha (s := s19) H19 (r 15) 16 24 (dest m a i j)
    (u64At m (src m a i j)) (by unfold lengthOf;decide) rfl (by rw [show get s19 16 = addr (a.out+usedAt m a i j) from rfl,← BitVec.ofNat_add,dest,Nat.add_right_comm]) (rfl) (SeenSize.u64At_lt _ _) W19.fit W19.allow
  let s21 := (put s20 12 (addr (src m a i (j+1)))).advancePC
  obtain ⟨step20,H21⟩ := logicalStep ha (s := s20) H20 12 (addr (src m a i (j+1)))
    (by decide) (by unfold lengthOf;decide) (immOp .ADD 12 12 8) rfl (by
      rw [immAdd,regs20,show get s19 12 = _ from ptr,show (8 : BitVec 12).zeroExtend 64 = addr 8 from rfl,← BitVec.ofNat_add,nextSource])
    (Event.mk.injEq .. |>.mpr ⟨H20.pc,H20.sp,rfl,rfl⟩) rfl rfl
  let s22 := (put s21 13 (addr (usedAt m a i (j+1)))).advancePC
  obtain ⟨step21,H22⟩ := logicalStep ha (s := s21) H21 13 (addr (usedAt m a i (j+1)))
    (by decide) (by unfold lengthOf;decide) (immOp .ADD 13 13 8) rfl (by
      rw [immAdd,show get s21 13 = get s20 13 from rfl,regs20,show get s19 13 = _ from used,show (8 : BitVec 12).zeroExtend 64 = addr 8 from rfl,← BitVec.ofNat_add,nextUsed])
    (Event.mk.injEq .. |>.mpr ⟨H21.pc,H21.sp,rfl,rfl⟩) rfl rfl
  let s23 := (put s22 11 (addr (leftBytes m a i (j+1)))).advancePC
  obtain ⟨step22,H23⟩ := logicalStep ha (s := s22) H22 11 (addr (leftBytes m a i (j+1)))
    (by decide) (by unfold lengthOf;decide) (immOp .SUB 11 11 8) rfl (by
      rw [immSub,show get s22 11 = get s20 11 from rfl,regs20,show get s19 11 = _ from left];exact congrArg (fun v => (put s22 11 v).advancePC) (leftStep hj))
    (Event.mk.injEq .. |>.mpr ⟨H22.pc,H22.sp,rfl,rfl⟩) rfl rfl
  have lbound : leftBytes m a i (j+1) < 2^64 := by
    have := (pieceBytes he hi k).2
    have : inside m a i < 2^64 := SeenSize.u64At_lt _ _
    unfold leftBytes;omega
  have step23 := single ha.1 H23.mem.loaded H23.running H23.pc (by unfold lengthOf;decide)
    (.cbz .W64 true (r 11) (-24)) rfl rfl rfl (ifNonzero e.prog s23 11 (-24) (x := leftBytes m a i (j+1)) rfl lbound) (Event.mk.injEq .. |>.mpr ⟨H23.pc,H23.sp,rfl,rfl⟩)
  refine thenRun step17 (thenRun step18 (thenRun step19 (thenRun step20 (thenRun step21 (thenRun step22 (thenRun step23 (?_)))))))
  have c' : Copied m s23.mem.read8 a (partialWords m a i (j+1)) := c.advance he ok hi k hj w19
  have t : get s23 0 = addr a.table := (regs20 0).trans tab
  have o : get s23 2 = addr a.out := (regs20 2).trans out
  have p : get s23 9 = addr (position m a i) := (regs20 9).trans pos
  have l : get s23 10 = addr a.bytes := (regs20 10).trans len
  have a14 : get s23 14 = addr (atIndex m a i) := (regs20 14).trans cur
  cases n with
  | zero =>
    have stop : j+1 = pieces m a i := sum
    simp only [Bool.false_eq_true,ite_false,decide_eq_false (by unfold leftBytes;omega : ¬leftBytes m a i (j+1) ≠ 0)]
    apply cont _ H23.follow _ t o p l _ a14
    · rw [more,ite_eq_left k,← stop];exact c'
    · rw [taken _ _ _ k,← stop];rfl
  | succ r =>
    simp only [ite_true,decide_eq_true (by unfold leftBytes;omega : leftBytes m a i (j+1) ≠ 0)]
    have go := ih r (by omega) (j := j+1) (by omega)
      (s23.setPC (s23.pc + (-24))) (H23.jump (-24) rfl) c'
    simp only [getPc] at go
    exact go t o p l rfl a14 rfl rfl

private theorem inspect (ha : admitted e m a) (he : Entry m a) (ok : Enough a)
    (hi : i < count m a) (cont : Resume e m a i tail)
    (s11 : State) (H11 : Ready e a 11 s11)
    (c : Copied m s11.mem.read8 a (collect m a i))
    (tab : get s11 0 = addr a.table) (out : get s11 2 = addr a.out)
    (pos : get s11 9 = addr (position m a i)) (len : get s11 10 = addr a.bytes)
    (used : get s11 13 = addr (usedAt m a i 0)) :
    Runs e m a s11 (classify e m a i tail) := by
  let s12 := (put s11 14 (addr (atIndex m a i))).advancePC
  obtain ⟨step11,H12⟩ := logicalStep ha (s := s11) H11 14 (addr (atIndex m a i))
    (by decide) (by unfold lengthOf;decide) (regOp .ADD (r 14) (r 0) (r 9)) rfl (by
      rw [addRegStep,tab,pos,← BitVec.ofNat_add];rfl)
    (Event.mk.injEq .. |>.mpr ⟨H11.pc,H11.sp,rfl,rfl⟩) rfl rfl
  obtain ⟨step12,H13⟩ := readStep ha (s := s12) H12 15 14 8 (atIndex m a i+8) (by decide)
    (by unfold lengthOf;decide) rfl (by rw [show get s12 14 = addr (atIndex m a i) from rfl,← BitVec.ofNat_add]) (kindCell he hi).permit
  have read12 : u64At s12.mem.read8 (atIndex m a i+8) = kind m a i := by
    exact c.load he ok (lengthLe he (Nat.le_of_lt hi)) hi (d := 8) (he.valid hi).1
  rw [read12] at step12 H13
  let s13 := (put s12 15 (addr (kind m a i))).advancePC
  let s14 := (s13.setPState (AddWithCarry64 (get s13 15) (~~~8) true).2).advancePC
  have H14 := H13.flags (AddWithCarry64 (get s13 15) (~~~8) true).2
  have step13 : Fragment e s13 s14 (quiet e 13) :=
    single ha.1 H13.mem.loaded H13.running H13.pc (by unfold lengthOf;decide)
    (.addSubImm .W64 .SUBS .xzr (r 15) 8 false) rfl rfl rfl (kindCmp _ _) (Event.mk.injEq .. |>.mpr ⟨H13.pc,H13.sp,rfl,rfl⟩)
  have cond14 : ConditionHolds .NE s14.pstate = decide (kind m a i ≠ 8) := by
    change ConditionHolds _ (AddWithCarry64 (get s13 15) (~~~8) true).2 = _
    exact compareNE (x := kind m a i) (y := 8) (SeenSize.u64At_lt _ _) (by decide)
  have step14 := single ha.1 H14.mem.loaded H14.running H14.pc (by unfold lengthOf;decide)
    (.bCond .NE 40) rfl rfl rfl (condBranch e.prog s14 _ 40 _ cond14) (Event.mk.injEq .. |>.mpr ⟨H14.pc,H14.sp,rfl,rfl⟩)
  refine thenRun step11 (thenRun step12 (thenRun step13 (thenRun step14 (?_))))
  by_cases k : kind m a i ≠ 8
  · rw [ite_eq_left k,decide_eq_true k]
    exact cont _ (H14.jump 40 rfl) (by rw [more,ite_eq_right k];exact c) tab out pos len
      (by rw [skip _ _ _ k];exact used) rfl
  rw [ite_eq_right k,decide_eq_false k]
  have k : kind m a i = 8 := Classical.byContradiction k
  let s15 := s14.advancePC
  have H15 : Ready e a 15 s15 := H14.follow
  obtain ⟨step15,H16⟩ := readStep ha (s := s15) H15 11 14 16 (atIndex m a i+16) (by decide)
    (by unfold lengthOf;decide) rfl (by rw [show get s15 14 = addr (atIndex m a i) from rfl,← BitVec.ofNat_add]) (innerCell he hi k).permit
  have read15 : u64At s15.mem.read8 (atIndex m a i+16) = inside m a i := by
    exact c.load he ok (lengthLe he (Nat.le_of_lt hi)) hi (d := 16) (by have := (he.valid hi).2.2 k;omega)
  rw [read15] at step15 H16
  let s16 := (put s15 11 (addr (inside m a i))).advancePC
  let s17 := (put s16 12 (addr (src m a i 0))).advancePC
  obtain ⟨step16,H17⟩ := logicalStep ha (s := s16) H16 12 (addr (src m a i 0))
    (by decide) (by unfold lengthOf;decide) (immOp .ADD 12 14 16) rfl (by
      rw [immAdd,show get s16 14 = addr (atIndex m a i) from rfl,show (16 : BitVec 12).zeroExtend 64 = addr 16 from rfl,← BitVec.ofNat_add];rfl)
    (Event.mk.injEq .. |>.mpr ⟨H16.pc,H16.sp,rfl,rfl⟩) rfl rfl
  refine thenRun step15 (thenRun step16 (?_))
  have bound := (pieceBytes he hi k).1
  obtain ⟨n,hn⟩ : ∃ n, pieces m a i = n+1 := ⟨pieces m a i-1,by omega⟩
  rw [hn]
  exact copy ha he ok hi k cont (j := 0) n (by omega) s17 H17 (by rw [NodeP2pAppend.zero];exact c)
    tab out pos len used rfl rfl (by rw [startLength he hi k];rfl)

private theorem done (ha : admitted e m a) (he : Entry m a) (ok : Enough a)
    (s27 : State) (H27 : Ready e a 27 s27)
    (c : Copied m s27.mem.read8 a (ref m a)) (out : get s27 2 = addr a.out)
    (used : get s27 13 = addr (usedAt m a (count m a) 0)) :
    Runs e m a s27 [writeLog e 27 (a.out+16),quiet e 28,quiet e 29] := by
  have W27 : Output a (a.out+16) := usedCell he
  obtain ⟨s28,step27,H28,w27,regs28⟩ := storeNext ha (s := s27) H27 (r 13) 2 16 (a.out+16)
    (a.used+a.added) (by unfold lengthOf;decide) rfl (by rw [out,← BitVec.ofNat_add]) (by change get s27 13 = _;rw [used,endUsed he]) (endBound he ok) W27.fit W27.allow
  exact thenRun step27 (finish28 ha s28 H28 (c.finish he ok w27))

private theorem loop (ha : admitted e m a) (he : Entry m a) (ok : Enough a)
    (sum : i+n = count m a) : Chain e m a i (scan e m a i n) := by
  induction n using Nat.strongRecOn generalizing i with
  | ind n ih =>
  intro s9 H9 c tab out pos len used
  let s10 := (s9.setPState (AddWithCarry64 (get s9 9) (~~~(get s9 10)) true).2).advancePC
  have H10 := H9.flags (AddWithCarry64 (get s9 9) (~~~(get s9 10)) true).2
  have step9 : Fragment e s9 s10 (quiet e 9) :=
    single ha.1 H9.mem.loaded H9.running H9.pc (by unfold lengthOf;decide)
    (regOp .SUBS .xzr (r 9) (r 10)) rfl rfl rfl (cmpStep _ _ _ _) (Event.mk.injEq .. |>.mpr ⟨H9.pc,H9.sp,rfl,rfl⟩)
  have cond10 : ConditionHolds .EQ s10.pstate = decide (i = count m a) := by
    change ConditionHolds _ (AddWithCarry64 (get s9 9) (~~~(get s9 10)) true).2 = _
    change (AddWithCarry64 _ _ true).2.z = _
    rw [pos,len,subZ]
    apply Bool.eq_iff_iff.mpr
    simp only [beq_iff_eq,decide_eq_true_eq,subZero,he.atEnd (show i ≤ count m a by omega)]
  have step10 := single ha.1 H10.mem.loaded H10.running H10.pc (by unfold lengthOf;decide)
    (.bCond .EQ 68) rfl rfl rfl (condBranch e.prog s10 _ 68 _ cond10) (Event.mk.injEq .. |>.mpr ⟨H10.pc,H10.sp,rfl,rfl⟩)
  cases n with
  | zero =>
    rw [Nat.add_zero] at sum
    subst i
    refine thenRun step9 (thenRun step10 ?_)
    rw [decide_eq_true rfl]
    exact done ha he ok _ (H10.jump 68 rfl) c out used
  | succ n =>
    have hi : i < count m a := by omega
    refine thenRun step9 (thenRun step10 ?_)
    rw [decide_eq_false (Nat.ne_of_lt hi)]
    exact inspect ha he ok hi (resume ha he ok hi (ih n (by omega) (i := i+1) (by omega)))
      _ H10.follow c tab out pos len used

theorem execution (e : Env) (m : Lantern.Reference.Memory) (a : Args)
    (he : Entry m a) (ha : admitted e m a) : Runs e m a e.state (footprint e m a) := by
  let s0 := e.state
  have mem : s0.mem.read8 = m := funext ha.2.memory
  have v0 : get s0 0 = addr a.table := ha.2.argRegs 0 (by simp [argsList])
  have v1 : get s0 1 = addr a.query := ha.2.argRegs 1 (by simp [argsList])
  have v2 : get s0 2 = addr a.out := ha.2.argRegs 2 (by simp [argsList])
  have H0 : Ready e a 0 s0 := by
    refine ⟨?_,ha.2.running,⟨ha.2.loaded,fun _ => rfl,fun _ h => h⟩,rfl,rfl,fun _ _ _ => rfl⟩
    unfold s0 pcAt;rw [ha.2.pc,ha.1.offset]

  obtain ⟨step0,H1⟩ := readStep ha (s := s0) H0 13 2 16 (a.out+16) (by decide)
    (by unfold lengthOf;decide) rfl (by rw [show get s0 2 = _ from v2,← BitVec.ofNat_add] <;> rfl) (header he 16 (by decide)).permit
  have read0 : u64At s0.mem.read8 (a.out+16) = a.used := by
    change u64At s0.mem.read8 _ = _;rw [mem];exact he.usedEq
  rw [read0] at step0 H1
  let s1 := (put s0 13 (addr (a.used))).advancePC
  obtain ⟨step1,H2⟩ := readStep ha (s := s1) H1 9 2 0 (a.out) (by decide)
    (by unfold lengthOf;decide) rfl (by rw [show get s1 2 = _ from v2,← BitVec.ofNat_add] <;> rfl) (header he 0 (by decide)).permit
  have read1 : u64At s1.mem.read8 (a.out) = a.capacity := by
    change u64At s0.mem.read8 _ = _;rw [mem];exact he.capacityEq
  rw [read1] at step1 H2
  let s2 := (put s1 9 (addr (a.capacity))).advancePC
  let s3 := (put s2 9 (addr a.capacity - 24#64)).advancePC
  obtain ⟨step2,H3⟩ := logicalStep ha (s := s2) H2 9 (addr a.capacity - 24#64)
    (by decide) (by unfold lengthOf;decide) (immOp .SUB 9 9 24) rfl (by
      rw [immSub];rfl)
    (Event.mk.injEq .. |>.mpr ⟨H2.pc,H2.sp,rfl,rfl⟩) rfl rfl
  let s4 := (put s3 9 (addr (a.capacity-24-a.used))).advancePC
  obtain ⟨step3,H4⟩ := logicalStep ha (s := s3) H3 9 (addr (a.capacity-24-a.used))
    (by decide) (by unfold lengthOf;decide) (regOp .SUB (r 9) (r 9) (r 13)) rfl (by
      rw [subRegStep,show get s3 9 = addr a.capacity - 24#64 from rfl,show get s3 13 = addr a.used from rfl,freeEq he])
    (Event.mk.injEq .. |>.mpr ⟨H3.pc,H3.sp,rfl,rfl⟩) rfl rfl
  obtain ⟨step4,H5⟩ := readStep ha (s := s4) H4 11 1 8 (a.query+8) (by decide)
    (by unfold lengthOf;decide) rfl (by rw [show get s4 1 = _ from v1,← BitVec.ofNat_add] <;> rfl) (query he 8 (by decide)).permit
  have read4 : u64At s4.mem.read8 (a.query+8) = a.added := by
    change u64At s0.mem.read8 _ = _;rw [mem];exact he.addedEq
  rw [read4] at step4 H5
  let s5 := (put s4 11 (addr (a.added))).advancePC
  let s6 := (s5.setPState (AddWithCarry64 (get s5 9) (~~~(get s5 11)) true).2).advancePC
  have H6 := H5.flags (AddWithCarry64 (get s5 9) (~~~(get s5 11)) true).2
  have step5 : Fragment e s5 s6 (quiet e 5) :=
    single ha.1 H5.mem.loaded H5.running H5.pc (by unfold lengthOf;decide)
    (regOp .SUBS .xzr (r 9) (r 11)) rfl rfl rfl (cmpStep _ _ _ _) (Event.mk.injEq .. |>.mpr ⟨H5.pc,H5.sp,rfl,rfl⟩)
  have cond6 : ConditionHolds .CC s6.pstate = decide (¬Enough a) := by
    change ConditionHolds _ (AddWithCarry64 (get s5 9) (~~~(get s5 11)) true).2 = _
    change (!(AddWithCarry64 (addr (a.capacity-24-a.used)) (~~~(addr a.added)) true).2.c) = _
    rw [subC]
    apply Bool.eq_iff_iff.mpr
    simp only [Bool.not_eq_true',decide_eq_false_iff_not,decide_eq_true_eq,Nat.not_le,shortEq he]
  have step6 := single ha.1 H6.mem.loaded H6.running H6.pc (by unfold lengthOf;decide)
    (.bCond .CC 96) rfl rfl rfl (condBranch e.prog s6 _ 96 _ cond6) (Event.mk.injEq .. |>.mpr ⟨H6.pc,H6.sp,rfl,rfl⟩)
  refine thenRun step0 (thenRun step1 (thenRun step2 (thenRun step3 (thenRun step4 (thenRun step5 (thenRun step6 (?_)))))))
  by_cases bad : ¬Enough a
  · rw [ite_eq_left bad,decide_eq_true bad]
    exact finish30 ha _ (H6.jump 96 rfl)
      (show Post m a 1 s0.mem.read8 by rw [mem];exact reject m a bad)
  rw [ite_eq_right bad,decide_eq_false bad]
  let s7 := s6.advancePC
  have H7 : Ready e a 7 s7 := H6.follow
  obtain ⟨step7,H8⟩ := readStep ha (s := s7) H7 10 1 0 (a.query) (by decide)
    (by unfold lengthOf;decide) rfl (by rw [show get s7 1 = _ from v1,← BitVec.ofNat_add] <;> rfl) (query he 0 (by decide)).permit
  have read7 : u64At s7.mem.read8 (a.query) = a.bytes := by
    change u64At s0.mem.read8 _ = _;rw [mem];exact he.bytesEq
  rw [read7] at step7 H8
  let s8 := (put s7 10 (addr (a.bytes))).advancePC
  let s9 := (put s8 9 (addr (position m a 0))).advancePC
  obtain ⟨step8,H9⟩ := logicalStep ha (s := s8) H8 9 (addr (position m a 0))
    (by decide) (by unfold lengthOf;decide) (movZ 9 0) rfl (by
      rw [movZStep];rfl)
    (Event.mk.injEq .. |>.mpr ⟨H8.pc,H8.sp,rfl,rfl⟩) rfl rfl
  exact thenRun step7 (thenRun step8 (loop ha he (Classical.byContradiction bad) (Nat.zero_add (count m a)) s9 H9
    (by change Copied m s0.mem.read8 a [];rw [mem];exact NodeP2pAppend.empty m a) v0 v2 rfl rfl rfl))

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
    fun hn q _ => rollback (a := a) out hn q, fun _ => rfl, ?_, ?_, hs.steps, rfl⟩, retOk.1⟩
  · intro c hc
    change c ∈ calls e trace at hc
    rw [hs.silent] at hc
    exact (List.not_mem_nil hc).elim
  · exact Nat.le_of_eq (stackUse_eq_zero_of_sp e _ hs.sp)


private theorem sameLog {e₁ e₂ : Env} {m₁ m₂ : Lantern.Reference.Memory} {a : Args}
    (he : Entry m₁ a) (he' : Entry m₂ a) (hp : SamePublic e₁ e₂)
    (hm : ∀ p, contract.readable m₁ a p → ¬contract.secret m₁ a p → m₁ p = m₂ p) :
    footprint e₁ m₁ a = footprint e₂ m₂ a := by
  obtain ⟨size,cell,tag⟩ := positionsAgree he he' (fun p h => hm p h (fun h => h.elim))
  have copies (i : Nat) (hi : i < count m₁ a) (l : List Event) (j n : Nat) :
      copyLog e₁ m₁ a i l j n = copyLog e₂ m₂ a i l j n := by
    induction n generalizing j with
    | zero => rfl
    | succ n ih =>
      obtain ⟨loc,prev⟩ := cell i (Nat.le_of_lt hi)
      rw [copyLog,copyLog,ih]
      simp only [src,dest,usedAt,loc,prev,readLog,writeLog,quiet,pcAt,hp.1,hp.2.2.2.2.2.1]
  have scans (i n : Nat) (sum : i+n = count m₁ a) :
      scan e₁ m₁ a i n = scan e₂ m₂ a i n := by
    induction n generalizing i with
    | zero => simp only [scan,readLog,writeLog,quiet,pcAt,hp.1,hp.2.2.2.2.2.1]
    | succ n ih =>
      have hi : i < count m₁ a := by omega
      have loc := (cell i (Nat.le_of_lt hi)).1
      obtain ⟨hk,hp'⟩ := tag i hi
      rw [scan,scan,ih (i+1) (by omega),classify,classify,← hk]
      by_cases k : kind m₁ a i ≠ 8
      · simp only [ite_eq_left k,carry,loc,readLog,writeLog,quiet,pcAt,hp.1,hp.2.2.2.2.2.1]
      · rw [ite_eq_right k,ite_eq_right k,packet,packet,copies i hi,hp' (Classical.byContradiction k)]
        simp only [carry,loc,readLog,writeLog,quiet,pcAt,hp.1,hp.2.2.2.2.2.1]
  rw [footprint,footprint,scans 0 _ (Nat.zero_add _),size]
  simp only [readLog,writeLog,quiet,pcAt,hp.1,hp.2.2.2.2.2.1]

theorem publicTrace : contract.PublicTrace (machine) := by
  intro e₁ e₂ m₁ m₂ a f₁ f₂ run₁ run₂ he₁ he₂ ha₁ ha₂ hp hm ex₁ ex₂
  obtain ⟨_, hw₁, _⟩ := execution e₁ m₁ a he₁ ha₁
  obtain ⟨_, hw₂, _⟩ := execution e₂ m₂ a he₂ ha₂
  obtain ⟨t₁, hx₁, rfl⟩ := ex₁
  obtain ⟨t₂, hx₂, rfl⟩ := ex₂
  rw [(DWalk.unique hx₁ hw₁).2, (DWalk.unique hx₂ hw₂).2]

  have same := sameLog he₁ he₂ hp hm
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

abbrev ControlTrace := Lantern.Reference.NodeP2pAppend.ControlTrace machine controlExecution

theorem controlTrace : ControlTrace := by
  intro e₁ e₂ m₁ m₂ a f₁ f₂ pcs₁ pcs₂ he₁ he₂ ha₁ ha₂ hp hm ex₁ ex₂
  obtain ⟨_, hw₁, _⟩ := execution e₁ m₁ a he₁ ha₁
  obtain ⟨_, hw₂, _⟩ := execution e₂ m₂ a he₂ ha₂
  obtain ⟨t₁, hx₁, rfl⟩ := ex₁
  obtain ⟨t₂, hx₂, rfl⟩ := ex₂
  rw [(DWalk.unique hx₁ hw₁).2, (DWalk.unique hx₂ hw₂).2]
  exact congrArg (List.map Event.pc) (sameLog he₁ he₂ hp hm)

private def sampleArgs : Args :=
  ⟨.minimal,0x2000000,0x2000008,0x2011000,0,0,0,24⟩
private def sampleBase : Lantern.Reference.Address := 0x37b040
private def sampleProg : Program := .ofWords sampleBase (words .minimal).toList
private def sampleData (p : Lantern.Reference.Address) : BitVec 8 :=
  if p = 0x2011000 then 24 else 0
private def sampleMem : Arm64.Memory := {
  cells := fun p => if sampleBase.toNat ≤ p.toNat ∧ p.toNat < sampleBase.toNat + 128 then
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
  textBytes := 128
  calleeName := fun _ => ""
  mkEvent := event
  stackBytes := 0
  entryOffset := 0
}

private theorem sampleLoaded : (sampleProg).CodeLoaded (sampleMem) := by
  unfold Program.CodeLoaded
  refine ⟨by decide, by decide, ?_⟩
  intro i hi
  change i < 128 at hi
  have hp : (sampleBase + addr i).toNat = 0x37b040 + i := by
    rw [BitVec.toNat_add, BitVec.toNat_ofNat, show sampleBase.toNat = 0x37b040 from rfl,
      Nat.mod_eq_of_lt (by omega : i < 2 ^ 64), Nat.mod_eq_of_lt (by omega)]
  have hi' : (sampleBase + addr i - sampleBase).toNat = i := by
    rw [show sampleBase + addr i - sampleBase = addr i by bv_omega]
    rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]
  have hc : (sampleMem).cells (sampleBase + addr i) = some (some Perm.rx, (sampleProg).code[i]) := by
    simp only [sampleMem, hp, show sampleBase.toNat = 0x37b040 from rfl, hi']
    rw [ite_eq_left (by omega : 0x37b040 ≤ 0x37b040 + i ∧ 0x37b040 + i < 0x37b040 + 128),
      getElem!_pos (sampleProg).code i hi]
  change (sampleMem).read8 (sampleBase + addr i) = _ ∧ (sampleMem).perm (sampleBase + addr i) = some Perm.rx ∧
    (sampleMem).isLazyFree (sampleBase + addr i) = false
  simp [Arm64.Memory.read8, Arm64.Memory.perm, Arm64.Memory.isLazyFree, hc] <;> exact ⟨rfl, rfl⟩

private theorem samplePerm (q : Lantern.Reference.Address) (hq : 0x37b040 + 128 ≤ q.toNat) :
    (sampleMem).canRead q 1 = true ∧ (sampleMem).canWrite q 1 = true := by
  have hc : (sampleMem).cells q = some (some Perm.rw, sampleData q) := by
    change (if 0x37b040 ≤ q.toNat ∧ q.toNat < 0x37b040 + 128 then _ else _) = _
    rw [ite_eq_right (by omega : ¬(0x37b040 ≤ q.toNat ∧ q.toNat < 0x37b040 + 128))]
  simp only [Arm64.Memory.canRead, Arm64.Memory.canWrite, Arm64.Memory.allPerm, Arm64.Memory.allNoLazyFree,
    Arm64.Memory.perm, Arm64.Memory.isLazyFree, hc]
  exact ⟨rfl, rfl⟩

theorem nonVacuity : ∃ e m a, contract.entry m a ∧ (machine).admissible e m a := by
  have ent : Entry (sampleMem).read8 sampleArgs := by
    constructor
    all_goals first
      | (unfold Fits; decide)
      | (unfold Apart; decide)
      | (exact ⟨0,⟨rfl,by intro i hi;omega⟩,by intro i hi;omega⟩)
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
      change Within (0x2011000+16) 8 q ∨ Within (0x2011000+24) 0 q at hq
      unfold Within at hq
      change 0x37b040 ≤ q.toNat ∧ q.toNat < 0x37b040 + 128 at h
      omega
    · intro q hq
      change 0x3000000 - 0 ≤ q.toNat ∧ q.toNat < 0x3000000 at hq
      omega
    · intro q hq
      change Within 0x2000000 0 q ∨ Within 0x2000008 16 q ∨ Within 0x2011000 24 q at hq
      unfold Within at hq
      exact ((samplePerm) q (by omega)).1
    · intro q hq
      change Writable sampleArgs q at hq
      change Within (0x2011000+16) 8 q ∨ Within (0x2011000+24) 0 q at hq
      unfold Within at hq
      exact (samplePerm) q (by omega)

end Lantern.Proofs.ARM64.lantern_node_p2p_append

namespace Lantern.ARM64.lantern_node_p2p_append

abbrev machine := Lantern.Proofs.ARM64.lantern_node_p2p_append.machine
abbrev stepBound := Lantern.Proofs.ARM64.lantern_node_p2p_append.stepBound

theorem equal : Lantern.Reference.NodeP2pAppend.spec.Equal .arm64 stepBound machine :=
  Lantern.Proofs.ARM64.lantern_node_p2p_append.equal

theorem publicTrace : Lantern.Reference.NodeP2pAppend.spec.PublicTrace machine :=
  Lantern.Proofs.ARM64.lantern_node_p2p_append.publicTrace

theorem nonVacuity : ∃ e m a, Lantern.Reference.NodeP2pAppend.spec.entry m a ∧ machine.admissible e m a :=
  Lantern.Proofs.ARM64.lantern_node_p2p_append.nonVacuity

theorem controlTrace : Lantern.Proofs.ARM64.lantern_node_p2p_append.ControlTrace :=
  Lantern.Proofs.ARM64.lantern_node_p2p_append.controlTrace

end Lantern.ARM64.lantern_node_p2p_append
