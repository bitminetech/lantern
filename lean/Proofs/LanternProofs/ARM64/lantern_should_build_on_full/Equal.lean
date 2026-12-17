import LanternProofs.ARM64.lantern_node_size.Steps
import LanternReference.EpochReset
import LanternProofs.ARM64.lantern_seen_size.TailOps
import LanternProofs.ARM64.lantern_store_size.Execution
import LanternReference.GetMaxPayloadGasLimit
import LanternProofs.ShouldBuildOnFull
import LanternModels.ARM64.lantern_should_build_on_fullImage
import LanternProofs.ARM64.lantern_app_store_slot.Loop

namespace Lantern.Proofs.ARM64.lantern_should_build_on_full

open Lantern.Proofs.SeenSize (addr_exact)
open Lantern.Proofs.ShouldBuildOnFull
open Lantern.Reference.EpochReset (Write)
open Lantern.Proofs.ARM64.lantern_seen_size (lsr lsl add adds cbnz)
open Arm64 Lantern.Contract Lantern.Models Lantern.Models.ARM64
open Lantern.Reference Lantern.Reference.ShouldBuildOnFull
open Lantern.Proofs.ARM64.Contract Lantern.Proofs.ARM64.Helpers Lantern.Proofs.ARM64.Helpers.Mem
open Lantern.Proofs.ARM64.lantern_app_store_slot
  (r get put load movZ regOp retInst event loadStep movZStep immOp subResult cmpStep subC subZ addRegStep subRegStep retStep
    getPutSame getPutOther getNext getPc pcAt advancePcAt pcForward)

set_option linter.unusedSimpArgs false
set_option maxHeartbeats 3800000
set_option maxRecDepth 6144

private abbrev contract := spec

abbrev stepBound (_ : Lantern.Reference.Memory) (_ : Args) := 16
abbrev Shape := Preset
abbrev shape (a : Args) := a.preset
def words (_ : Shape) := lantern_should_build_on_full.words0
def lengthOf (_ : Shape) := 16

private abbrev field (dst base : Nat) (off : BitVec 64) : Instr :=
  .ldr .W64 .X64 false (r dst) (.Offset (r base) off)

private abbrev publish (src : Reg) (base : Nat) (off : BitVec 64) : Instr :=
  .str .X64 src (.Offset (r base) off)

def instruction (_ : Shape) : Nat → Instr
  | 0 => field 2 0 0
  | 1 => .addSubImm .W64 .ADDS (r 2) (r 2) 1 false
  | 2 => .bCond .CS 48
  | 3 => field 3 0 8
  | 4 => field 4 0 16
  | 5 => .addSubShift .W64 .SUBS .xzr (r 2) (r 3) .LSL 0
  | 6 => .bCond .NE 20
  | 7 => field 5 0 24
  | 8 => field 6 0 32
  | 9 => .logicalShift .W64 .ORR (r 5) (r 5) (r 6) .LSL 0
  | 10 => .logicalShift .W64 .BIC (r 4) (r 4) (r 5) .LSL 0
  | 11 => publish (r 4) 1 0
  | 12 => movZ 0 0
  | 13 => retInst
  | 14 => movZ 0 4
  | 15 => retInst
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




private theorem finish12 {e : Env} {a : Args} {m : Lantern.Reference.Memory}
    (ha : admitted e m a) (b : State) (h : Ready e a 12 b)
    (ok : Post m a 0 b.mem.read8) : Runs e m a b [quiet e 12, quiet e 13] := by
  have pc := h.pc
  have loaded : e.prog.CodeLoaded b.mem := h.mem.loaded
  let d := (put b 0 0).advancePC
  let f := d.setPC (ret e)
  have pd : d.pc = pcAt e 13 := advancePcAt (s := put b 0 0) pc
  have saved (k : Nat) (lo : 18 ≤ k) (up : k ≤ 30) : get d k = get e.state k := by
    have same : get b k = get b k := rfl
    simp only [d,getNext,getPutOther _ _ _ _ (apartReg lo up (by decide : 0 < 18)),same]
    exact h.saved k lo up
  have last : e.prog.evalInst retInst d = f := by
    rw [retStep,saved 30 (by decide) (by decide)]
    rfl
  have fetched := fetch (s := d) (i := ⟨13,by unfold lengthOf;decide⟩) ha.1 loaded pd
  rw [show instruction (shape a) 13 = retInst by rfl] at fetched
  have done := DWalk.last (s := d) (prog := e.prog) (mkEv := e.mkEvent) h.running
    fetched (by rfl) (by rw [last]; exact h.running)
  have obs : e.mkEvent retInst d = quiet e 13 := by
    rw [ha.1.mkEvent]
    exact Event.mk.injEq .. |>.mpr ⟨pd,h.sp,rfl,rfl⟩
  rw [last,obs] at done

  have third : Fragment e b d (quiet e 12) :=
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




private theorem finish14 {e : Env} {a : Args} {m : Lantern.Reference.Memory}
    (ha : admitted e m a) (b : State) (h : Ready e a 14 b)
    (ok : Post m a 4 b.mem.read8) : Runs e m a b [quiet e 14, quiet e 15] := by
  have pc := h.pc
  have loaded : e.prog.CodeLoaded b.mem := h.mem.loaded
  let d := (put b 0 4).advancePC
  let f := d.setPC (ret e)
  have pd : d.pc = pcAt e 15 := advancePcAt (s := put b 0 4) pc
  have saved (k : Nat) (lo : 18 ≤ k) (up : k ≤ 30) : get d k = get e.state k := by
    have same : get b k = get b k := rfl
    simp only [d,getNext,getPutOther _ _ _ _ (apartReg lo up (by decide : 0 < 18)),same]
    exact h.saved k lo up
  have last : e.prog.evalInst retInst d = f := by
    rw [retStep,saved 30 (by decide) (by decide)]
    rfl
  have fetched := fetch (s := d) (i := ⟨15,by unfold lengthOf;decide⟩) ha.1 loaded pd
  rw [show instruction (shape a) 15 = retInst by rfl] at fetched
  have done := DWalk.last (s := d) (prog := e.prog) (mkEv := e.mkEvent) h.running
    fetched (by rfl) (by rw [last]; exact h.running)
  have obs : e.mkEvent retInst d = quiet e 15 := by
    rw [ha.1.mkEvent]
    exact Event.mk.injEq .. |>.mpr ⟨pd,h.sp,rfl,rfl⟩
  rw [last,obs] at done

  have third : Fragment e b d (quiet e 14) :=
    single ha.1 loaded h.running pc (by unfold lengthOf;decide) (movZ 0 4)
      (by rfl) rfl rfl
      (movZStep e.prog b 0 4) (Event.mk.injEq .. |>.mpr ⟨pc,h.sp,rfl,rfl⟩)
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



def failure (e : Env) := [quiet e 14,quiet e 15]
def last (e : Env) (a : Args) := [writeLog e 11 a.out,quiet e 12,quiet e 13]
def votePath (e : Env) (a : Args) :=
  readLog e 7 (a.view+24) :: readLog e 8 (a.view+32) :: quiet e 9 :: quiet e 10 :: last e a
def request (e : Env) (a : Args) :=
  readLog e 3 (a.view+8) :: readLog e 4 (a.view+16) :: quiet e 5 :: quiet e 6 ::
    if nextSlot a ≠ a.requested.toNat then last e a else votePath e a
def footprint (e : Env) (_m : Lantern.Reference.Memory) (a : Args) :=
  readLog e 0 a.view :: quiet e 1 :: quiet e 2 ::
    if 2^64 ≤ nextSlot a then failure e else request e a

private theorem followBranch {e : Env} {a : Args} {m : Lantern.Reference.Memory}
    (ha : admitted e m a) {s : State} {i : Nat} (h : Ready e a i s)
    (small : i < lengthOf (shape a)) (op : Instr) (hw : instruction (shape a) i = op)
    (flag : Prop) [Decidable flag] (d : BitVec 64) (off : addr (4*i) + d = addr (4*14))
    (step : e.prog.evalInst op s = s.setPC (if decide flag then s.pc + d else s.pc + 4))
    (noRet : isReturn op = false) (noCall : isCall op = false) (obs : event op s = quiet e i)
    (fail : flag → Post m a 4 s.mem.read8)
    (l : List Event) (next : ¬flag → Ready e a (i+1) s.advancePC → Runs e m a s.advancePC l) :
    Runs e m a s (quiet e i :: if flag then failure e else l) := by
  have st := single ha.1 h.mem.loaded h.running h.pc small op hw noRet noCall step obs
  refine thenRun st ?_
  by_cases bad : flag
  · simp only [bad,decide_true,ite_true];exact finish14 ha _ (h.jump d off) (fail bad)
  · simp only [bad,decide_false,ite_false];exact next bad h.follow

private theorem flagsNext {e : Env} {a : Args} {m : Lantern.Reference.Memory}
    (ha : admitted e m a) {s : State} {i : Nat} (h : Ready e a i s)
    (dst : Nat) (v : BitVec 64) (flags : PState) (small : dst < 18)
    (hi : i < lengthOf (shape a)) (op : Instr) (hw : instruction (shape a) i = op)
    (heval : e.prog.evalInst op s = ((put s dst v).setPState flags).advancePC)
    (hQuiet : event op s = quiet e i) (hx : isReturn op = false) (hy : isCall op = false) :
    let b := ((put s dst v).setPState flags).advancePC
    Fragment e s b (quiet e i) ∧ Ready e a (i+1) b := by
  intro b
  refine ⟨single ha.1 h.mem.loaded h.running h.pc hi op hw hx hy heval hQuiet,
    ⟨advancePcAt (s := (put s dst v).setPState flags) h.pc,h.running,h.mem,h.sp,h.fp,?_⟩⟩
  intro j lo up
  simp only [b,getNext,getPS,getPutOther _ _ _ _ (apartReg lo up small),h.saved j lo up]


private theorem answer {e : Env} {a : Args} {m : Lantern.Reference.Memory}
    (ha : admitted e m a) (he : Entry m a) (good : nextSlot a < 2^64)
    (s : State) (h : Ready e a 11 s) (mem : s.mem.read8 = m)
    (out : get s 1 = addr a.out) (v : get s 4 = addr (flag a).toNat) :
    Runs e m a s (last e a) := by
  obtain ⟨t,st,ht,w,_⟩ := storeNext ha h (r 4) 1 0 a.out (flag a).toNat
    (by unfold lengthOf;decide) rfl (by rw [out];exact BitVec.add_zero _) v (flag_lt a)
    he.outFit (fun _ hw => hw)
  refine thenRun st (finish12 ha t ht (accepted good w.holds.2 ?_))
  rw [← mem]
  exact w.frame

private theorem combine (p : Program) (s : State) :
    p.evalInst (.logicalShift .W64 .ORR (r 5) (r 5) (r 6) .LSL 0) s =
      (put s 5 (get s 5 ||| get s 6)).advancePC := by
  simp [Program.evalInst, execInstWithSvc, shiftVal, shift64, evalLogical, State.readReg, State.writeReg]

private theorem clear (p : Program) (s : State) :
    p.evalInst (.logicalShift .W64 .BIC (r 4) (r 4) (r 5) .LSL 0) s =
      (put s 4 (get s 4 &&& ~~~(get s 5))).advancePC := by
  simp [Program.evalInst, execInstWithSvc, shiftVal, shift64, evalLogical, State.readReg, State.writeReg]

private theorem subZero (x y : BitVec 64) : x-y = 0 ↔ x = y := by bv_omega

private theorem stage7 {e : Env} {a : Args} {m : Lantern.Reference.Memory}
    (ha : admitted e m a) (he : Entry m a) (good : nextSlot a < 2^64)
    (s7 : State) (H7 : Ready e a 7 s7) (mem : s7.mem.read8 = m)
    (v0 : get s7 0 = addr a.view) (v1 : get s7 1 = addr a.out)
    (v4 : get s7 4 = addr a.full.toNat) (same : nextSlot a = a.requested.toNat) :
    Runs e m a s7 (votePath e a) := by
  have hb : a.view+40 ≤ 2^64 := he.viewFit
  let s8 := (put s7 5 (addr (u64At s7.mem.read8 (a.view+24)))).advancePC
  obtain ⟨step7,H8⟩ := readStep ha (s := s7) H7 5 0 24 (a.view+24) (by decide)
    (by unfold lengthOf;decide) rfl (by rw [show get s7 0 = addr a.view from v0,← BitVec.ofNat_add] <;> rfl)
    (by intro j hj;rw [← BitVec.ofNat_add];unfold Readable Within;rw [BitVec.toNat_ofNat,Nat.mod_eq_of_lt (by omega)];omega)
  have val8 : get s8 5 = addr a.late.toNat := by
    rw [show get s8 5 = addr (u64At s7.mem.read8 (a.view+24)) from rfl,show s7.mem.read8 = m from mem,he.lateEq]
  let s9 := (put s8 6 (addr (u64At s8.mem.read8 (a.view+32)))).advancePC
  obtain ⟨step8,H9⟩ := readStep ha (s := s8) H8 6 0 32 (a.view+32) (by decide)
    (by unfold lengthOf;decide) rfl (by rw [show get s8 0 = addr a.view from v0,← BitVec.ofNat_add] <;> rfl)
    (by intro j hj;rw [← BitVec.ofNat_add];unfold Readable Within;rw [BitVec.toNat_ofNat,Nat.mod_eq_of_lt (by omega)];omega)
  have val9 : get s9 6 = addr a.missing.toNat := by
    rw [show get s9 6 = addr (u64At s8.mem.read8 (a.view+32)) from rfl,show s8.mem.read8 = m from mem,he.missingEq]
  let s10 := (put s9 5 (addr a.late.toNat ||| addr a.missing.toNat)).advancePC
  obtain ⟨step9,H10⟩ := logicalStep ha (s := s9) H9 5 (addr a.late.toNat ||| addr a.missing.toNat)
    (by decide) (by unfold lengthOf;decide) (.logicalShift .W64 .ORR (r 5) (r 5) (r 6) .LSL 0) rfl (by
      rw [combine]
      rw [show get s9 5 = addr a.late.toNat from val8,val9])
    (Event.mk.injEq .. |>.mpr ⟨H9.pc,H9.sp,rfl,rfl⟩) rfl rfl
  let s11 := (put s10 4 (addr (flag a).toNat)).advancePC
  obtain ⟨step10,H11⟩ := logicalStep ha (s := s10) H10 4 (addr (flag a).toNat)
    (by decide) (by unfold lengthOf;decide) (.logicalShift .W64 .BIC (r 4) (r 4) (r 5) .LSL 0) rfl (by
      rw [clear]
      rw [show get s10 4 = addr a.full.toNat from v4,
        show get s10 5 = addr a.late.toNat ||| addr a.missing.toNat from rfl,mask a same])
    (Event.mk.injEq .. |>.mpr ⟨H10.pc,H10.sp,rfl,rfl⟩) rfl rfl
  exact thenRun step7 (thenRun step8 (thenRun step9 (thenRun step10 (answer ha he good s11 H11 mem v1 rfl))))
private theorem stage3 {e : Env} {a : Args} {m : Lantern.Reference.Memory}
    (ha : admitted e m a) (he : Entry m a) (good : nextSlot a < 2^64)
    (s3 : State) (H3 : Ready e a 3 s3) (mem : s3.mem.read8 = m)
    (v0 : get s3 0 = addr a.view) (v1 : get s3 1 = addr a.out)
    (v2 : get s3 2 = addr (nextSlot a)) :
    Runs e m a s3 (request e a) := by
  have hb : a.view+40 ≤ 2^64 := he.viewFit
  let s4 := (put s3 3 (addr (u64At s3.mem.read8 (a.view+8)))).advancePC
  obtain ⟨step3,H4⟩ := readStep ha (s := s3) H3 3 0 8 (a.view+8) (by decide)
    (by unfold lengthOf;decide) rfl (by rw [show get s3 0 = addr a.view from v0,← BitVec.ofNat_add] <;> rfl)
    (by intro j hj;rw [← BitVec.ofNat_add];unfold Readable Within;rw [BitVec.toNat_ofNat,Nat.mod_eq_of_lt (by omega)];omega)
  have val4 : get s4 3 = addr a.requested.toNat := by
    rw [show get s4 3 = addr (u64At s3.mem.read8 (a.view+8)) from rfl,show s3.mem.read8 = m from mem,he.requestedEq]
  let s5 := (put s4 4 (addr (u64At s4.mem.read8 (a.view+16)))).advancePC
  obtain ⟨step4,H5⟩ := readStep ha (s := s4) H4 4 0 16 (a.view+16) (by decide)
    (by unfold lengthOf;decide) rfl (by rw [show get s4 0 = addr a.view from v0,← BitVec.ofNat_add] <;> rfl)
    (by intro j hj;rw [← BitVec.ofNat_add];unfold Readable Within;rw [BitVec.toNat_ofNat,Nat.mod_eq_of_lt (by omega)];omega)
  have val5 : get s5 4 = addr a.full.toNat := by
    rw [show get s5 4 = addr (u64At s4.mem.read8 (a.view+16)) from rfl,show s4.mem.read8 = m from mem,he.fullEq]
  let s6 := (s5.setPState (AddWithCarry64 (get s5 2) (~~~(get s5 3)) true).2).advancePC
  have H6 := H5.flags (AddWithCarry64 (get s5 2) (~~~(get s5 3)) true).2
  have step5 : Fragment e s5 s6 (quiet e 5) :=
    single ha.1 H5.mem.loaded H5.running H5.pc (by unfold lengthOf;decide)
      (.addSubShift .W64 .SUBS .xzr (r 2) (r 3) .LSL 0) rfl rfl rfl
      (cmpStep _ _ _ _) (Event.mk.injEq .. |>.mpr ⟨H5.pc,H5.sp,rfl,rfl⟩)
  have cond : ConditionHolds .NE s6.pstate = decide (nextSlot a ≠ a.requested.toNat) := by
    change (!(AddWithCarry64 (get s5 2) (~~~(get s5 3)) true).2.z) = _
    rw [subZ,show get s5 2 = addr (nextSlot a) from v2,show get s5 3 = addr a.requested.toNat from val4]
    apply Bool.eq_iff_iff.mpr
    simp only [Bool.not_eq_true',beq_eq_false_iff_ne,decide_eq_true_eq,ne_eq,subZero,natEq _ _ good (fits a).2]
  have st := condBranch e.prog s6 .NE 20 _ cond
  have step6 := single ha.1 H6.mem.loaded H6.running H6.pc (by unfold lengthOf;decide)
    (.bCond .NE 20) rfl rfl rfl st (Event.mk.injEq .. |>.mpr ⟨H6.pc,H6.sp,rfl,rfl⟩)
  unfold request
  refine thenRun step3 (thenRun step4 (thenRun step5 (thenRun step6 ?_)))
  by_cases diff : nextSlot a ≠ a.requested.toNat
  · rw [ite_eq_left diff,decide_eq_true diff]
    exact answer ha he good _ (H6.jump 20 rfl) mem v1 (val5.trans (other a diff))
  · rw [ite_eq_right diff,decide_eq_false diff]
    exact stage7 ha he good _ H6.follow mem v0 v1 val5 (by omega)

theorem execution (e : Env) (m : Lantern.Reference.Memory) (a : Args)
    (he : Entry m a) (ha : admitted e m a) : Runs e m a e.state (footprint e m a) := by
  let s0 := e.state
  have mem : s0.mem.read8 = m := funext ha.2.memory
  have hb : a.view+40 ≤ 2^64 := he.viewFit
  have v0 : get s0 0 = addr a.view := ha.2.argRegs 0 (by simp [argsList])
  have v1 : get s0 1 = addr a.out := ha.2.argRegs 1 (by simp [argsList])
  have H0 : Ready e a 0 s0 := by
    refine ⟨?_,ha.2.running,⟨ha.2.loaded,fun _ => rfl,fun _ h => h⟩,rfl,rfl,fun _ _ _ => rfl⟩
    unfold s0 pcAt;rw [ha.2.pc,ha.1.offset]
  unfold footprint

  let s1 := (put s0 2 (addr (u64At s0.mem.read8 (a.view)))).advancePC
  obtain ⟨step0,H1⟩ := readStep ha (s := s0) H0 2 0 0 (a.view) (by decide)
    (by unfold lengthOf;decide) rfl (by rw [show get s0 0 = addr a.view from v0,← BitVec.ofNat_add] <;> rfl)
    (by intro j hj;rw [← BitVec.ofNat_add];unfold Readable Within;rw [BitVec.toNat_ofNat,Nat.mod_eq_of_lt (by omega)];omega)
  have val1 : get s1 2 = addr a.head.toNat := by
    rw [show get s1 2 = addr (u64At s0.mem.read8 (a.view)) from rfl,show s0.mem.read8 = m from mem,he.headEq]
  let ps := (AddWithCarry64 (addr a.head.toNat) (addr 1) false).2
  let s2 := ((put s1 2 (addr (nextSlot a))).setPState ps).advancePC
  obtain ⟨step1,H2⟩ := flagsNext ha (s := s1) H1 2 (addr (nextSlot a)) ps (by decide)
    (by unfold lengthOf;decide) (.addSubImm .W64 .ADDS (r 2) (r 2) 1 false) rfl (by
      rw [lantern_node_size.addsImmStep]
      change ((put s1 2 (get s1 2 + addr 1)).setPState (AddWithCarry64 (get s1 2) (addr 1) false).2).advancePC = _
      rw [val1,← BitVec.ofNat_add];rfl)
    (Event.mk.injEq .. |>.mpr ⟨H1.pc,H1.sp,rfl,rfl⟩) rfl rfl
  refine thenRun step0 (thenRun step1 ?_)
  refine followBranch ha (s := s2) H2 (by unfold lengthOf;decide) (.bCond .CS 48) rfl
    (2^64 ≤ nextSlot a) 48 rfl (by
      apply condBranch
      exact lantern_seen_size.sumCarryOfNat (fits a).1 (by decide : 1 < 2^64))
    rfl rfl (Event.mk.injEq .. |>.mpr ⟨H2.pc,H2.sp,rfl,rfl⟩) (fun fail => ?_) _ ?_
  · rw [show s2.mem.read8 = m from mem];exact reject m fail
  intro good h
  exact stage3 ha he (by omega) _ h mem v0 v1 rfl

theorem safety (e : Env) (m : Lantern.Reference.Memory) (a : Args) (he : Entry m a) :
    Safe e a (footprint e m a) (stepBound m a) := by
  have nil : Safe e a [] 0 := ⟨by simp,rfl,by simp,by simp⟩
  have bad : Safe e a (failure e) 2 := (nil.skip 15).skip 14
  have hb := (show a.view+40 ≤ 2^64 from he.viewFit)
  have rd (p : Nat) (hp : a.view ≤ p ∧ p+8 ≤ a.view+40) :
      ∀ j, j < 8 → if false then Writable a (addr p + addr j) else Readable a (addr p + addr j) := by
    intro j hj;change Readable a _;rw [← BitVec.ofNat_add]
    unfold Readable Within;rw [BitVec.toNat_ofNat,Nat.mod_eq_of_lt (by omega)];omega

  have lastSafe : Safe e a (last e a) 3 := by
    refine ((nil.skip 13).skip 12).io 11 true a.out 8 ?_
    intro j hj;change Writable a _
    exact addr_within_sub he.outFit (by decide : 0+8 ≤ 8) hj
  have votes : Safe e a (votePath e a) 7 :=
    ((((lastSafe.skip 10).skip 9).io 8 false (a.view+32) 8 (rd _ (by omega))).io 7 false
      (a.view+24) 8 (rd _ (by omega)))
  have cond : Safe e a (if nextSlot a ≠ a.requested.toNat then last e a else votePath e a) 7 := by
    split
    · exact lastSafe.raise (by decide)
    · exact votes
  have next : Safe e a (request e a) 11 :=
    ((((cond.skip 6).skip 5).io 4 false (a.view+16) 8 (rd _ (by omega))).io 3 false
      (a.view+8) 8 (rd _ (by omega)))
  have branch : Safe e a (if 2^64 ≤ nextSlot a then failure e else request e a) 11 := by
    split
    · exact bad.raise (by decide)
    · exact next
  exact (((branch.skip 2).skip 1).io 0 false a.view 8 (rd _ (by omega))).raise (by unfold stepBound;decide)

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

  simp only [footprint,request,last,votePath,failure,readLog,writeLog,quiet,pcAt,hp.1,hp.2.2.2.2.2.1]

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

abbrev ControlTrace := Lantern.Reference.ShouldBuildOnFull.ControlTrace machine controlExecution

theorem controlTrace : ControlTrace := by
  intro e₁ e₂ m₁ m₂ a f₁ f₂ pcs₁ pcs₂ he₁ he₂ ha₁ ha₂ hp hm ex₁ ex₂
  obtain ⟨_, hw₁, _⟩ := execution e₁ m₁ a he₁ ha₁
  obtain ⟨_, hw₂, _⟩ := execution e₂ m₂ a he₂ ha₂
  obtain ⟨t₁, hx₁, rfl⟩ := ex₁
  obtain ⟨t₂, hx₂, rfl⟩ := ex₂
  rw [(DWalk.unique hx₁ hw₁).2, (DWalk.unique hx₂ hw₂).2]
  exact congrArg (List.map Event.pc) (sameLog he₁ hp hm)
private def sampleArgs : Args :=
  ⟨.minimal,0x2000000,0x2011000,0,1,true,false,false⟩
private def sampleBase : Lantern.Reference.Address := 0x37b040
private def sampleProg : Program := .ofWords sampleBase (words .minimal).toList
private def sampleData (p : Lantern.Reference.Address) : BitVec 8 :=
  if p = 0x2000008 ∨ p = 0x2000010 then 1 else 0
private def sampleMem : Arm64.Memory := {
  cells := fun p => if sampleBase.toNat ≤ p.toNat ∧ p.toNat < sampleBase.toNat + 64 then
    some (some Perm.rx, (sampleProg).code[(p - sampleBase).toNat]!)
    else some (some Perm.rw, sampleData p)
}
private def sampleEnv : Env := {
  state := {
    pc := sampleBase
    sp := 0x3000000
    regs := (RegFile.empty.write 0 (addr sampleArgs.view)).write 1 (addr sampleArgs.out)
    mem := (sampleMem)
    status := .Running
  }
  prog := (sampleProg)
  base := sampleBase
  textBytes := 64
  calleeName := fun _ => ""
  mkEvent := event
  stackBytes := 0
  entryOffset := 0
}

private theorem sampleLoaded : (sampleProg).CodeLoaded (sampleMem) := by
  unfold Program.CodeLoaded
  refine ⟨by decide, by decide, ?_⟩
  intro i hi
  change i < 64 at hi
  have hp : (sampleBase + addr i).toNat = 0x37b040 + i := by
    rw [BitVec.toNat_add, BitVec.toNat_ofNat, show sampleBase.toNat = 0x37b040 from rfl,
      Nat.mod_eq_of_lt (by omega : i < 2 ^ 64), Nat.mod_eq_of_lt (by omega)]
  have hi' : (sampleBase + addr i - sampleBase).toNat = i := by
    rw [show sampleBase + addr i - sampleBase = addr i by bv_omega]
    rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]
  have hc : (sampleMem).cells (sampleBase + addr i) = some (some Perm.rx, (sampleProg).code[i]) := by
    simp only [sampleMem, hp, show sampleBase.toNat = 0x37b040 from rfl, hi']
    rw [ite_eq_left (by omega : 0x37b040 ≤ 0x37b040 + i ∧ 0x37b040 + i < 0x37b040 + 64),
      getElem!_pos (sampleProg).code i hi]
  change (sampleMem).read8 (sampleBase + addr i) = _ ∧ (sampleMem).perm (sampleBase + addr i) = some Perm.rx ∧
    (sampleMem).isLazyFree (sampleBase + addr i) = false
  simp [Arm64.Memory.read8, Arm64.Memory.perm, Arm64.Memory.isLazyFree, hc] <;> exact ⟨rfl, rfl⟩

private theorem samplePerm (q : Lantern.Reference.Address) (hq : 0x37b040 + 64 ≤ q.toNat) :
    (sampleMem).canRead q 1 = true ∧ (sampleMem).canWrite q 1 = true := by
  have hc : (sampleMem).cells q = some (some Perm.rw, sampleData q) := by
    change (if 0x37b040 ≤ q.toNat ∧ q.toNat < 0x37b040 + 64 then _ else _) = _
    rw [ite_eq_right (by omega : ¬(0x37b040 ≤ q.toNat ∧ q.toNat < 0x37b040 + 64))]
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
      have hw : Within 0x2011000 8 q := hq
      unfold Within at hw
      change 0x37b040 ≤ q.toNat ∧ q.toNat < 0x37b040 + 64 at h
      omega
    · intro q hq
      change 0x3000000 - 0 ≤ q.toNat ∧ q.toNat < 0x3000000 at hq
      omega
    · intro q hq
      change Within 0x2000000 40 q at hq
      unfold Within at hq
      exact ((samplePerm) q (by omega)).1
    · intro q hq
      change Writable sampleArgs q at hq
      have hw : Within 0x2011000 8 q := hq
      unfold Within at hw
      exact (samplePerm) q (by omega)

end Lantern.Proofs.ARM64.lantern_should_build_on_full

namespace Lantern.ARM64.lantern_should_build_on_full

abbrev machine := Lantern.Proofs.ARM64.lantern_should_build_on_full.machine
abbrev stepBound := Lantern.Proofs.ARM64.lantern_should_build_on_full.stepBound

theorem equal : Lantern.Reference.ShouldBuildOnFull.spec.Equal .arm64 stepBound machine :=
  Lantern.Proofs.ARM64.lantern_should_build_on_full.equal

theorem publicTrace : Lantern.Reference.ShouldBuildOnFull.spec.PublicTrace machine :=
  Lantern.Proofs.ARM64.lantern_should_build_on_full.publicTrace

theorem nonVacuity : ∃ e m a, Lantern.Reference.ShouldBuildOnFull.spec.entry m a ∧ machine.admissible e m a :=
  Lantern.Proofs.ARM64.lantern_should_build_on_full.nonVacuity

theorem controlTrace : Lantern.Proofs.ARM64.lantern_should_build_on_full.ControlTrace :=
  Lantern.Proofs.ARM64.lantern_should_build_on_full.controlTrace

end Lantern.ARM64.lantern_should_build_on_full
