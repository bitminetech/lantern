import LanternProofs.ARM64.lantern_node_size.Steps
import LanternReference.EpochReset
import LanternProofs.ARM64.lantern_seen_size.TailOps
import LanternProofs.ARM64.lantern_store_size.Execution
import LanternReference.GetMaxPayloadGasLimit
import LanternProofs.CommitteeKey
import LanternModels.ARM64.lantern_committee_keyImage
import LanternProofs.ARM64.lantern_app_store_slot.Loop

namespace Lantern.Proofs.ARM64.lantern_committee_key

open Lantern.Proofs.SeenSize (addr_exact)
open Lantern.Proofs.CommitteeKey
open Lantern.Reference.EpochReset (Write)
open Lantern.Proofs.ARM64.lantern_seen_size (lsr lsl add adds cbnz)
open Arm64 Lantern.Contract Lantern.Models Lantern.Models.ARM64
open Lantern.Reference Lantern.Reference.CommitteeKey
open Lantern.Proofs.ARM64.Contract Lantern.Proofs.ARM64.Helpers Lantern.Proofs.ARM64.Helpers.Mem
open Lantern.Proofs.ARM64.lantern_app_store_slot
  (r get put load movZ regOp retInst event loadStep movZStep immOp subResult cmpStep subC subZ addRegStep subRegStep retStep
    getPutSame getPutOther getNext getPc pcAt advancePcAt pcForward)

set_option linter.unusedSimpArgs false
set_option maxHeartbeats 3800000
set_option maxRecDepth 6144

private abbrev contract := spec

abbrev stepBound (_ : Lantern.Reference.Memory) (_ : Args) := 45
abbrev Shape := Preset
abbrev shape (a : Args) := a.preset
def instWords : Shape → Array (BitVec 32)
  | .mainnet => lantern_committee_key.words0
  | .minimal => lantern_committee_key.words1
def lengthOf (_ : Shape) := 45

private abbrev field (dst base : Nat) (off : BitVec 64) : Instr :=
  .ldr .W64 .X64 false (r dst) (.Offset (r base) off)

private abbrev publish (src : Reg) (base : Nat) (off : BitVec 64) : Instr :=
  .str .X64 src (.Offset (r base) off)

def instruction (p : Shape) : Nat → Instr
  | 0 => field 9 1 0
  | 1 => field 10 0 48
  | 2 => .addSubImm .W64 .SUBS .xzr (r 9) 5 false
  | 3 => .bCond .CC 32
  | 4 => immOp .SUB 9 9 4
  | 5 => lsr 11 10 (CommitteeKey.shift p)
  | 6 => regOp .SUBS .xzr (r 11) (r 9)
  | 7 => .bCond .CC 80
  | 8 => lsl 9 9 (CommitteeKey.shift p)
  | 9 => immOp .SUB 9 9 1
  | 10 => .b 8
  | 11 => movZ 9 0
  | 12 => regOp .SUBS .xzr (r 10) (r 9)
  | 13 => .bCond .LS 56
  | 14 => regOp .SUB (r 10) (r 10) (r 9)
  | 15 => movZ 11 (BitVec.ofNat 16 (window p))
  | 16 => regOp .SUBS .xzr (r 11) (r 10)
  | 17 => .bCond .CC 40
  | 18 => immOp .SUB 11 11 1
  | 19 => .logicalShift .W64 .AND (r 9) (r 9) (r 11) .LSL 0
  | 20 => lsl 9 9 5
  | 21 => regOp .ADD (r 9) (r 0) (r 9)
  | 22 => field 12 9 184
  | 23 => field 13 9 192
  | 24 => field 14 9 200
  | 25 => field 15 9 208
  | 26 => .b 20
  | 27 => movZ 12 0
  | 28 => movZ 13 0
  | 29 => movZ 14 0
  | 30 => movZ 15 0
  | 31 => field 9 0 16
  | 32 => field 10 0 24
  | 33 => field 11 0 32
  | 34 => field 16 0 40
  | 35 => publish (r 12) 2 32
  | 36 => publish (r 13) 2 40
  | 37 => publish (r 14) 2 48
  | 38 => publish (r 15) 2 56
  | 39 => publish (r 9) 2 64
  | 40 => publish (r 10) 2 72
  | 41 => publish (r 11) 2 80
  | 42 => publish (r 16) 2 88
  | 43 => movZ 0 0
  | 44 => retInst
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

def saveLog (e : Env) (a : Args) : List Event :=
  writeLog e 35 (dest a 0) :: writeLog e 36 (dest a 1) :: writeLog e 37 (dest a 2) :: writeLog e 38 (dest a 3) :: writeLog e 39 (dest a 4) :: writeLog e 40 (dest a 5) :: writeLog e 41 (dest a 6) :: writeLog e 42 (dest a 7) :: quiet e 43 :: quiet e 44 :: []

def tailLog (e : Env) (a : Args) : List Event :=
  readLog e 31 (a.view+16) :: readLog e 32 (a.view+24) :: readLog e 33 (a.view+32) :: readLog e 34 (a.view+40) :: saveLog e a

def zeroLog (e : Env) (a : Args) : List Event :=
  quiet e 27 :: quiet e 28 :: quiet e 29 :: quiet e 30 :: tailLog e a

def selectedLog (e : Env) (a : Args) : List Event :=
  quiet e 18 :: quiet e 19 :: quiet e 20 :: quiet e 21 :: readLog e 22 (root a+0*8) :: readLog e 23 (root a+1*8) :: readLog e 24 (root a+2*8) :: readLog e 25 (root a+3*8) :: quiet e 26 :: tailLog e a

def ageLog (e : Env) (a : Args) : List Event :=
  quiet e 14 :: quiet e 15 :: quiet e 16 :: quiet e 17 :: if window a.preset < a.current-target a then zeroLog e a else selectedLog e a

def compareLog (e : Env) (a : Args) : List Event :=
  quiet e 12 :: quiet e 13 :: if a.current ≤ target a then zeroLog e a else ageLog e a

def earlyLog (e : Env) (a : Args) : List Event :=
  quiet e 11 :: compareLog e a

def computeLog (e : Env) (a : Args) : List Event :=
  quiet e 8 :: quiet e 9 :: quiet e 10 :: compareLog e a

def checkLog (e : Env) (a : Args) : List Event :=
  quiet e 4 :: quiet e 5 :: quiet e 6 :: quiet e 7 :: if Future a then zeroLog e a else computeLog e a

def footprint (e : Env) (a : Args) : List Event :=
  readLog e 0 (a.epoch) :: readLog e 1 (a.view+48) :: quiet e 2 :: quiet e 3 :: if a.number < 5 then earlyLog e a else checkLog e a

theorem safety (e : Env) (m : Lantern.Reference.Memory) (a : Args) (he : Entry m a) :
    Safe e a (footprint e a) (stepBound m a) := by
  have nil : Safe e a [] 0 := ⟨by simp,rfl,by simp,by simp⟩
  have tail : Safe e a (tailLog e a) 14 := ((((((((((((((nil.skip 44).skip 43).io 42 true (dest a 7) 8 (outputCell he 7 (by decide)).permit).io 41 true (dest a 6) 8 (outputCell he 6 (by decide)).permit).io 40 true (dest a 5) 8 (outputCell he 5 (by decide)).permit).io 39 true (dest a 4) 8 (outputCell he 4 (by decide)).permit).io 38 true (dest a 3) 8 (outputCell he 3 (by decide)).permit).io 37 true (dest a 2) 8 (outputCell he 2 (by decide)).permit).io 36 true (dest a 1) 8 (outputCell he 1 (by decide)).permit).io 35 true (dest a 0) 8 (outputCell he 0 (by decide)).permit).io 34 false (a.view+40) 8 (fieldCell he 40 (by decide) (by decide)).permit).io 33 false (a.view+32) 8 (fieldCell he 32 (by decide) (by decide)).permit).io 32 false (a.view+24) 8 (fieldCell he 24 (by decide) (by decide)).permit).io 31 false (a.view+16) 8 (fieldCell he 16 (by decide) (by decide)).permit)
  have zero : Safe e a (zeroLog e a) 18 := ((((tail.skip 30).skip 29).skip 28).skip 27)
  have sel : Safe e a (selectedLog e a) 23 := (((((((((tail.skip 26).io 25 false (root a+3*8) 8 (rootCell he 3 (by decide)).permit).io 24 false (root a+2*8) 8 (rootCell he 2 (by decide)).permit).io 23 false (root a+1*8) 8 (rootCell he 1 (by decide)).permit).io 22 false (root a+0*8) 8 (rootCell he 0 (by decide)).permit).skip 21).skip 20).skip 19).skip 18)
  have age : Safe e a (ageLog e a) 27 := by
    unfold ageLog
    split
    · exact ((((zero.skip 17).skip 16).skip 15).skip 14).raise (by omega)
    · exact ((((sel.skip 17).skip 16).skip 15).skip 14)
  have cmp : Safe e a (compareLog e a) 29 := by
    unfold compareLog
    split
    · exact ((zero.skip 13).skip 12).raise (by omega)
    · exact ((age.skip 13).skip 12).raise (by omega)
  have test : Safe e a (checkLog e a) 36 := by
    unfold checkLog
    split
    · exact ((((zero.skip 7).skip 6).skip 5).skip 4).raise (by omega)
    · exact (((((((cmp.skip 10).skip 9).skip 8).skip 7).skip 6).skip 5).skip 4).raise (by omega)
  unfold footprint stepBound
  split
  · exact (((((cmp.skip 11).skip 3).skip 2).io 1 false (a.view+48) 8 (fieldCell he 48 (by decide) (by decide)).permit).io 0 false (a.epoch) 8 (epochCell he).permit).raise (by omega)
  · exact ((((test.skip 3).skip 2).io 1 false (a.view+48) 8 (fieldCell he 48 (by decide) (by decide)).permit).io 0 false (a.epoch) 8 (epochCell he).permit).raise (by omega)

theorem sameFootprintAt {e₁ e₂ : Env} {a : Args}
    (base : e₁.base = e₂.base) (sp : e₁.state.sp = e₂.state.sp) :
    footprint e₁ a = footprint e₂ a := by
  simp only [footprint,earlyLog,checkLog,computeLog,compareLog,ageLog,zeroLog,selectedLog,
    tailLog,saveLog,readLog,writeLog,quiet,pcAt,base,sp]

private theorem sameLog {e₁ e₂ : Env} {a : Args} (hp : SamePublic e₁ e₂) :
    footprint e₁ a = footprint e₂ a := by
  exact sameFootprintAt hp.1 hp.2.2.2.2.2.1

private theorem condLo (x y : BitVec 64) :
    ConditionHolds .CC (AddWithCarry64 x (~~~y) true).2 = decide (x.toNat < y.toNat) := by
  simp only [ConditionHolds,subC]
  apply Bool.eq_iff_iff.mpr
  simp

private theorem condLe (x y : BitVec 64) :
    ConditionHolds .LS (AddWithCarry64 x (~~~y) true).2 = decide (x.toNat ≤ y.toNat) := by
  simp only [ConditionHolds,subC,subZ]
  apply Bool.eq_iff_iff.mpr
  simp
  bv_omega

section
attribute [local irreducible] u64At target

private theorem publishKey (ha : admitted e m a) (he : Entry m a)
    (s35 : State) (H35 : Ready e a 35 s35) (mem : s35.mem.read8 = m)
    (out : get s35 2 = addr (a.out))
    (v0 : get s35 12 = addr (Lantern.Reference.CommitteeKey.word m a 0))
    (v1 : get s35 13 = addr (Lantern.Reference.CommitteeKey.word m a 1))
    (v2 : get s35 14 = addr (Lantern.Reference.CommitteeKey.word m a 2))
    (v3 : get s35 15 = addr (Lantern.Reference.CommitteeKey.word m a 3))
    (v4 : get s35 9 = addr (Lantern.Reference.CommitteeKey.word m a 4))
    (v5 : get s35 10 = addr (Lantern.Reference.CommitteeKey.word m a 5))
    (v6 : get s35 11 = addr (Lantern.Reference.CommitteeKey.word m a 6))
    (v7 : get s35 16 = addr (Lantern.Reference.CommitteeKey.word m a 7))
    : Runs e m a s35 (saveLog e a) := by
  have c0 : Copied m s35.mem.read8 a 0 := by rw [mem];exact empty ..
  have W35 : Output a (dest a 0) := outputCell he 0 (by decide)
  obtain ⟨s36,step35,H36,w35,regs36⟩ := storeNext ha (s := s35) H35 (r 12) 2 32 (dest a 0)
    (Lantern.Reference.CommitteeKey.word m a 0) (by unfold lengthOf;decide) rfl (by rw [out,← BitVec.ofNat_add] <;> rfl) (by change get s35 12 = _;rw [v0]) (valueBound m a 0) W35.fit W35.allow
  have c1 : Copied m s36.mem.read8 a 1 := c0.push he (by decide) rfl w35
  have W36 : Output a (dest a 1) := outputCell he 1 (by decide)
  obtain ⟨s37,step36,H37,w36,regs37⟩ := storeNext ha (s := s36) H36 (r 13) 2 40 (dest a 1)
    (Lantern.Reference.CommitteeKey.word m a 1) (by unfold lengthOf;decide) rfl (by rw [regs36 2,out,← BitVec.ofNat_add] <;> rfl) (by change get s36 13 = _;rw [regs36 13,v1]) (valueBound m a 1) W36.fit W36.allow
  have c2 : Copied m s37.mem.read8 a 2 := c1.push he (by decide) rfl w36
  have W37 : Output a (dest a 2) := outputCell he 2 (by decide)
  obtain ⟨s38,step37,H38,w37,regs38⟩ := storeNext ha (s := s37) H37 (r 14) 2 48 (dest a 2)
    (Lantern.Reference.CommitteeKey.word m a 2) (by unfold lengthOf;decide) rfl (by rw [regs37 2,regs36 2,out,← BitVec.ofNat_add] <;> rfl) (by change get s37 14 = _;rw [regs37 14,regs36 14,v2]) (valueBound m a 2) W37.fit W37.allow
  have c3 : Copied m s38.mem.read8 a 3 := c2.push he (by decide) rfl w37
  have W38 : Output a (dest a 3) := outputCell he 3 (by decide)
  obtain ⟨s39,step38,H39,w38,regs39⟩ := storeNext ha (s := s38) H38 (r 15) 2 56 (dest a 3)
    (Lantern.Reference.CommitteeKey.word m a 3) (by unfold lengthOf;decide) rfl (by rw [regs38 2,regs37 2,regs36 2,out,← BitVec.ofNat_add] <;> rfl) (by change get s38 15 = _;rw [regs38 15,regs37 15,regs36 15,v3]) (valueBound m a 3) W38.fit W38.allow
  have c4 : Copied m s39.mem.read8 a 4 := c3.push he (by decide) rfl w38
  have W39 : Output a (dest a 4) := outputCell he 4 (by decide)
  obtain ⟨s40,step39,H40,w39,regs40⟩ := storeNext ha (s := s39) H39 (r 9) 2 64 (dest a 4)
    (Lantern.Reference.CommitteeKey.word m a 4) (by unfold lengthOf;decide) rfl (by rw [regs39 2,regs38 2,regs37 2,regs36 2,out,← BitVec.ofNat_add] <;> rfl) (by change get s39 9 = _;rw [regs39 9,regs38 9,regs37 9,regs36 9,v4]) (valueBound m a 4) W39.fit W39.allow
  have c5 : Copied m s40.mem.read8 a 5 := c4.push he (by decide) rfl w39
  have W40 : Output a (dest a 5) := outputCell he 5 (by decide)
  obtain ⟨s41,step40,H41,w40,regs41⟩ := storeNext ha (s := s40) H40 (r 10) 2 72 (dest a 5)
    (Lantern.Reference.CommitteeKey.word m a 5) (by unfold lengthOf;decide) rfl (by rw [regs40 2,regs39 2,regs38 2,regs37 2,regs36 2,out,← BitVec.ofNat_add] <;> rfl) (by change get s40 10 = _;rw [regs40 10,regs39 10,regs38 10,regs37 10,regs36 10,v5]) (valueBound m a 5) W40.fit W40.allow
  have c6 : Copied m s41.mem.read8 a 6 := c5.push he (by decide) rfl w40
  have W41 : Output a (dest a 6) := outputCell he 6 (by decide)
  obtain ⟨s42,step41,H42,w41,regs42⟩ := storeNext ha (s := s41) H41 (r 11) 2 80 (dest a 6)
    (Lantern.Reference.CommitteeKey.word m a 6) (by unfold lengthOf;decide) rfl (by rw [regs41 2,regs40 2,regs39 2,regs38 2,regs37 2,regs36 2,out,← BitVec.ofNat_add] <;> rfl) (by change get s41 11 = _;rw [regs41 11,regs40 11,regs39 11,regs38 11,regs37 11,regs36 11,v6]) (valueBound m a 6) W41.fit W41.allow
  have c7 : Copied m s42.mem.read8 a 7 := c6.push he (by decide) rfl w41
  have W42 : Output a (dest a 7) := outputCell he 7 (by decide)
  obtain ⟨s43,step42,H43,w42,regs43⟩ := storeNext ha (s := s42) H42 (r 16) 2 88 (dest a 7)
    (Lantern.Reference.CommitteeKey.word m a 7) (by unfold lengthOf;decide) rfl (by rw [regs42 2,regs41 2,regs40 2,regs39 2,regs38 2,regs37 2,regs36 2,out,← BitVec.ofNat_add] <;> rfl) (by change get s42 16 = _;rw [regs42 16,regs41 16,regs40 16,regs39 16,regs38 16,regs37 16,regs36 16,v7]) (valueBound m a 7) W42.fit W42.allow
  have c8 : Copied m s43.mem.read8 a 8 := c7.push he (by decide) rfl w42
  exact thenRun step35 (thenRun step36 (thenRun step37 (thenRun step38 (thenRun step39 (thenRun step40 (thenRun step41 (thenRun step42 (finish43 ha s43 H43 (c8.finish he)))))))))

private theorem genesis (ha : admitted e m a) (he : Entry m a)
    (s31 : State) (H31 : Ready e a 31 s31) (mem : s31.mem.read8 = m)
    (view : get s31 0 = addr (a.view))
    (out : get s31 2 = addr (a.out))
    (v0 : get s31 12 = addr (Lantern.Reference.CommitteeKey.word m a 0))
    (v1 : get s31 13 = addr (Lantern.Reference.CommitteeKey.word m a 1))
    (v2 : get s31 14 = addr (Lantern.Reference.CommitteeKey.word m a 2))
    (v3 : get s31 15 = addr (Lantern.Reference.CommitteeKey.word m a 3))
    : Runs e m a s31 (tailLog e a) := by
  obtain ⟨step31,H32⟩ := readStep ha (s := s31) H31 9 0 16 (a.view+16) (by decide)
    (by unfold lengthOf;decide) rfl (by rw [show get s31 0 = _ from view,← BitVec.ofNat_add]) (fieldCell he 16 (by decide) (by decide)).permit
  have read31 : u64At s31.mem.read8 (a.view+16) = Lantern.Reference.CommitteeKey.word m a 4 := by
    change u64At s31.mem.read8 _ = _;rw [mem];exact lastWord m a 0
  rw [read31] at step31 H32
  let s32 := (put s31 9 (addr (Lantern.Reference.CommitteeKey.word m a 4))).advancePC
  obtain ⟨step32,H33⟩ := readStep ha (s := s32) H32 10 0 24 (a.view+24) (by decide)
    (by unfold lengthOf;decide) rfl (by rw [show get s32 0 = _ from view,← BitVec.ofNat_add]) (fieldCell he 24 (by decide) (by decide)).permit
  have read32 : u64At s32.mem.read8 (a.view+24) = Lantern.Reference.CommitteeKey.word m a 5 := by
    change u64At s31.mem.read8 _ = _;rw [mem];exact lastWord m a 1
  rw [read32] at step32 H33
  let s33 := (put s32 10 (addr (Lantern.Reference.CommitteeKey.word m a 5))).advancePC
  obtain ⟨step33,H34⟩ := readStep ha (s := s33) H33 11 0 32 (a.view+32) (by decide)
    (by unfold lengthOf;decide) rfl (by rw [show get s33 0 = _ from view,← BitVec.ofNat_add]) (fieldCell he 32 (by decide) (by decide)).permit
  have read33 : u64At s33.mem.read8 (a.view+32) = Lantern.Reference.CommitteeKey.word m a 6 := by
    change u64At s31.mem.read8 _ = _;rw [mem];exact lastWord m a 2
  rw [read33] at step33 H34
  let s34 := (put s33 11 (addr (Lantern.Reference.CommitteeKey.word m a 6))).advancePC
  obtain ⟨step34,H35⟩ := readStep ha (s := s34) H34 16 0 40 (a.view+40) (by decide)
    (by unfold lengthOf;decide) rfl (by rw [show get s34 0 = _ from view,← BitVec.ofNat_add]) (fieldCell he 40 (by decide) (by decide)).permit
  have read34 : u64At s34.mem.read8 (a.view+40) = Lantern.Reference.CommitteeKey.word m a 7 := by
    change u64At s31.mem.read8 _ = _;rw [mem];exact lastWord m a 3
  rw [read34] at step34 H35
  let s35 := (put s34 16 (addr (Lantern.Reference.CommitteeKey.word m a 7))).advancePC
  exact thenRun step31 (thenRun step32 (thenRun step33 (thenRun step34 (publishKey ha he s35 H35 mem out v0 v1 v2 v3 rfl rfl rfl rfl))))

private theorem noRoot (ha : admitted e m a) (he : Entry m a) (bad : ¬Hit a)
    (s27 : State) (H27 : Ready e a 27 s27) (mem : s27.mem.read8 = m)
    (view : get s27 0 = addr (a.view))
    (out : get s27 2 = addr (a.out))
    : Runs e m a s27 (zeroLog e a) := by
  let s28 := (put s27 12 (addr (Lantern.Reference.CommitteeKey.word m a 0))).advancePC
  obtain ⟨step27,H28⟩ := logicalStep ha (s := s27) H27 12 (addr (Lantern.Reference.CommitteeKey.word m a 0))
    (by decide) (by unfold lengthOf;decide) (movZ 12 0) rfl (by
      rw [movZStep,noWord m bad 0 (by decide)];rfl)
    (Event.mk.injEq .. |>.mpr ⟨H27.pc,H27.sp,rfl,rfl⟩) rfl rfl
  let s29 := (put s28 13 (addr (Lantern.Reference.CommitteeKey.word m a 1))).advancePC
  obtain ⟨step28,H29⟩ := logicalStep ha (s := s28) H28 13 (addr (Lantern.Reference.CommitteeKey.word m a 1))
    (by decide) (by unfold lengthOf;decide) (movZ 13 0) rfl (by
      rw [movZStep,noWord m bad 1 (by decide)];rfl)
    (Event.mk.injEq .. |>.mpr ⟨H28.pc,H28.sp,rfl,rfl⟩) rfl rfl
  let s30 := (put s29 14 (addr (Lantern.Reference.CommitteeKey.word m a 2))).advancePC
  obtain ⟨step29,H30⟩ := logicalStep ha (s := s29) H29 14 (addr (Lantern.Reference.CommitteeKey.word m a 2))
    (by decide) (by unfold lengthOf;decide) (movZ 14 0) rfl (by
      rw [movZStep,noWord m bad 2 (by decide)];rfl)
    (Event.mk.injEq .. |>.mpr ⟨H29.pc,H29.sp,rfl,rfl⟩) rfl rfl
  let s31 := (put s30 15 (addr (Lantern.Reference.CommitteeKey.word m a 3))).advancePC
  obtain ⟨step30,H31⟩ := logicalStep ha (s := s30) H30 15 (addr (Lantern.Reference.CommitteeKey.word m a 3))
    (by decide) (by unfold lengthOf;decide) (movZ 15 0) rfl (by
      rw [movZStep,noWord m bad 3 (by decide)];rfl)
    (Event.mk.injEq .. |>.mpr ⟨H30.pc,H30.sp,rfl,rfl⟩) rfl rfl
  exact thenRun step27 (thenRun step28 (thenRun step29 (thenRun step30 (genesis ha he s31 H31 mem view out rfl rfl rfl rfl))))

private theorem selectRoot (ha : admitted e m a) (he : Entry m a) (ok : Hit a)
    (s18 : State) (H18 : Ready e a 18 s18) (mem : s18.mem.read8 = m)
    (view : get s18 0 = addr (a.view))
    (out : get s18 2 = addr (a.out))
    (goal : get s18 9 = addr (target a))
    (win : get s18 11 = addr (window a.preset))
    : Runs e m a s18 (selectedLog e a) := by
  let s19 := (put s18 11 (addr (window a.preset-1))).advancePC
  obtain ⟨step18,H19⟩ := logicalStep ha (s := s18) H18 11 (addr (window a.preset-1))
    (by decide) (by unfold lengthOf;decide) (immOp .SUB 11 11 1) rfl (by
      rw [immSub,win,← maskEq];rfl)
    (Event.mk.injEq .. |>.mpr ⟨H18.pc,H18.sp,rfl,rfl⟩) rfl rfl
  let s20 := (put s19 9 (addr (target a % window a.preset))).advancePC
  obtain ⟨step19,H20⟩ := logicalStep ha (s := s19) H19 9 (addr (target a % window a.preset))
    (by decide) (by unfold lengthOf;decide) (.logicalShift .W64 .AND (r 9) (r 9) (r 11) .LSL 0) rfl (by
      change (put s19 9 (get s19 9 &&& (addr (window a.preset-1) <<< 0))).advancePC = _
      rw [show get s19 9 = _ from goal,BitVec.shiftLeft_zero,mask he ok])
    (Event.mk.injEq .. |>.mpr ⟨H19.pc,H19.sp,rfl,rfl⟩) rfl rfl
  let s21 := (put s20 9 (addr (stride a))).advancePC
  obtain ⟨step20,H21⟩ := logicalStep ha (s := s20) H20 9 (addr (stride a))
    (by decide) (by unfold lengthOf;decide) (lsl 9 9 5) rfl (by
      rw [lantern_seen_size.lslStep _ _ _ _ _ (by decide) (by decide),← scale];rfl)
    (Event.mk.injEq .. |>.mpr ⟨H20.pc,H20.sp,rfl,rfl⟩) rfl rfl
  let s22 := (put s21 9 (addr (a.view+stride a))).advancePC
  obtain ⟨step21,H22⟩ := logicalStep ha (s := s21) H21 9 (addr (a.view+stride a))
    (by decide) (by unfold lengthOf;decide) (regOp .ADD (r 9) (r 0) (r 9)) rfl (by
      rw [addRegStep,show get s21 0 = _ from view,show get s21 9 = addr (stride a) from rfl,← BitVec.ofNat_add])
    (Event.mk.injEq .. |>.mpr ⟨H21.pc,H21.sp,rfl,rfl⟩) rfl rfl
  obtain ⟨step22,H23⟩ := readStep ha (s := s22) H22 12 9 184 (root a+0*8) (by decide)
    (by unfold lengthOf;decide) rfl (by exact location a 0) (rootCell he 0 (by decide)).permit
  have read22 : u64At s22.mem.read8 (root a+0*8) = Lantern.Reference.CommitteeKey.word m a 0 := by
    change u64At s18.mem.read8 _ = _;rw [mem];exact yesWord m ok 0 (by decide)
  rw [read22] at step22 H23
  let s23 := (put s22 12 (addr (Lantern.Reference.CommitteeKey.word m a 0))).advancePC
  obtain ⟨step23,H24⟩ := readStep ha (s := s23) H23 13 9 192 (root a+1*8) (by decide)
    (by unfold lengthOf;decide) rfl (by exact location a 1) (rootCell he 1 (by decide)).permit
  have read23 : u64At s23.mem.read8 (root a+1*8) = Lantern.Reference.CommitteeKey.word m a 1 := by
    change u64At s18.mem.read8 _ = _;rw [mem];exact yesWord m ok 1 (by decide)
  rw [read23] at step23 H24
  let s24 := (put s23 13 (addr (Lantern.Reference.CommitteeKey.word m a 1))).advancePC
  obtain ⟨step24,H25⟩ := readStep ha (s := s24) H24 14 9 200 (root a+2*8) (by decide)
    (by unfold lengthOf;decide) rfl (by exact location a 2) (rootCell he 2 (by decide)).permit
  have read24 : u64At s24.mem.read8 (root a+2*8) = Lantern.Reference.CommitteeKey.word m a 2 := by
    change u64At s18.mem.read8 _ = _;rw [mem];exact yesWord m ok 2 (by decide)
  rw [read24] at step24 H25
  let s25 := (put s24 14 (addr (Lantern.Reference.CommitteeKey.word m a 2))).advancePC
  obtain ⟨step25,H26⟩ := readStep ha (s := s25) H25 15 9 208 (root a+3*8) (by decide)
    (by unfold lengthOf;decide) rfl (by exact location a 3) (rootCell he 3 (by decide)).permit
  have read25 : u64At s25.mem.read8 (root a+3*8) = Lantern.Reference.CommitteeKey.word m a 3 := by
    change u64At s18.mem.read8 _ = _;rw [mem];exact yesWord m ok 3 (by decide)
  rw [read25] at step25 H26
  let s26 := (put s25 15 (addr (Lantern.Reference.CommitteeKey.word m a 3))).advancePC
  have step26 : Fragment e s26 (s26.setPC (s26.pc + 20)) (quiet e 26) :=
    single ha.1 H26.mem.loaded H26.running H26.pc (by unfold lengthOf;decide)
    (.b 20) rfl rfl rfl (by simp only [Program.evalInst,execInstWithSvc]) (Event.mk.injEq .. |>.mpr ⟨H26.pc,H26.sp,rfl,rfl⟩)
  exact thenRun step18 (thenRun step19 (thenRun step20 (thenRun step21 (thenRun step22 (thenRun step23 (thenRun step24 (thenRun step25 (thenRun step26 (genesis ha he _ (H26.jump 20 rfl) mem view out rfl rfl rfl rfl)))))))))

private theorem checkAge (ha : admitted e m a) (he : Entry m a) (past : target a < a.current)
    (s14 : State) (H14 : Ready e a 14 s14) (mem : s14.mem.read8 = m)
    (view : get s14 0 = addr (a.view))
    (out : get s14 2 = addr (a.out))
    (goal : get s14 9 = addr (target a))
    (now : get s14 10 = addr (a.current))
    : Runs e m a s14 (ageLog e a) := by
  let s15 := (put s14 10 (addr (a.current-target a))).advancePC
  obtain ⟨step14,H15⟩ := logicalStep ha (s := s14) H14 10 (addr (a.current-target a))
    (by decide) (by unfold lengthOf;decide) (regOp .SUB (r 10) (r 10) (r 9)) rfl (by
      rw [subRegStep,now,goal,age he past])
    (Event.mk.injEq .. |>.mpr ⟨H14.pc,H14.sp,rfl,rfl⟩) rfl rfl
  let s16 := (put s15 11 (addr (window a.preset))).advancePC
  obtain ⟨step15,H16⟩ := logicalStep ha (s := s15) H15 11 (addr (window a.preset))
    (by decide) (by unfold lengthOf;decide) (movZ 11 (BitVec.ofNat 16 (window (shape a)))) rfl (by
      rw [movZStep];congr 2;unfold shape;cases a.preset <;> rfl)
    (Event.mk.injEq .. |>.mpr ⟨H15.pc,H15.sp,rfl,rfl⟩) rfl rfl
  let s17 := (s16.setPState (AddWithCarry64 (get s16 11) (~~~(get s16 10)) true).2).advancePC
  have H17 := H16.flags (AddWithCarry64 (get s16 11) (~~~(get s16 10)) true).2
  have step16 : Fragment e s16 s17 (quiet e 16) :=
    single ha.1 H16.mem.loaded H16.running H16.pc (by unfold lengthOf;decide)
    (regOp .SUBS .xzr (r 11) (r 10)) rfl rfl rfl (cmpStep _ _ _ _) (Event.mk.injEq .. |>.mpr ⟨H16.pc,H16.sp,rfl,rfl⟩)
  have cond17 : ConditionHolds .CC s17.pstate = decide (window a.preset < a.current-target a) := by
    change ConditionHolds _ (AddWithCarry64 (get s16 11) (~~~(get s16 10)) true).2 = _
    have := currentBound he
    rw [condLo,show get s16 11 = addr (window a.preset) from rfl,show get s16 10 = addr (a.current-target a) from rfl,
      addr_exact (by cases a.preset <;> decide),addr_exact (by omega)]
  have step17 := single ha.1 H17.mem.loaded H17.running H17.pc (by unfold lengthOf;decide)
    (.bCond .CC 40) rfl rfl rfl (condBranch e.prog s17 _ 40 _ cond17) (Event.mk.injEq .. |>.mpr ⟨H17.pc,H17.sp,rfl,rfl⟩)
  refine thenRun step14 (thenRun step15 (thenRun step16 (thenRun step17 (?_))))
  by_cases choice : window a.preset < a.current-target a
  · rw [ite_eq_left choice,decide_eq_true choice]
    exact noRoot ha he (fun h => Nat.not_lt_of_ge h.2 choice) _ (H17.jump 40 rfl) mem view out
  rw [ite_eq_right choice,decide_eq_false choice]
  exact selectRoot ha he ⟨past,Nat.le_of_not_lt choice⟩ _ H17.follow mem view out goal rfl

private theorem checkSlot (ha : admitted e m a) (he : Entry m a) (lim : target a ≤ a.current)
    (s12 : State) (H12 : Ready e a 12 s12) (mem : s12.mem.read8 = m)
    (view : get s12 0 = addr (a.view))
    (out : get s12 2 = addr (a.out))
    (goal : get s12 9 = addr (target a))
    (now : get s12 10 = addr (a.current))
    : Runs e m a s12 (compareLog e a) := by
  let s13 := (s12.setPState (AddWithCarry64 (get s12 10) (~~~(get s12 9)) true).2).advancePC
  have H13 := H12.flags (AddWithCarry64 (get s12 10) (~~~(get s12 9)) true).2
  have step12 : Fragment e s12 s13 (quiet e 12) :=
    single ha.1 H12.mem.loaded H12.running H12.pc (by unfold lengthOf;decide)
    (regOp .SUBS .xzr (r 10) (r 9)) rfl rfl rfl (cmpStep _ _ _ _) (Event.mk.injEq .. |>.mpr ⟨H12.pc,H12.sp,rfl,rfl⟩)
  have cond13 : ConditionHolds .LS s13.pstate = decide (a.current ≤ target a) := by
    change ConditionHolds _ (AddWithCarry64 (get s12 10) (~~~(get s12 9)) true).2 = _
    have := currentBound he
    rw [condLe,now,goal,addr_exact (by omega),addr_exact (by omega)]
  have step13 := single ha.1 H13.mem.loaded H13.running H13.pc (by unfold lengthOf;decide)
    (.bCond .LS 56) rfl rfl rfl (condBranch e.prog s13 _ 56 _ cond13) (Event.mk.injEq .. |>.mpr ⟨H13.pc,H13.sp,rfl,rfl⟩)
  refine thenRun step12 (thenRun step13 (?_))
  by_cases choice : a.current ≤ target a
  · rw [ite_eq_left choice,decide_eq_true choice]
    exact noRoot ha he (fun h => Nat.not_le_of_lt h.1 choice) _ (H13.jump 56 rfl) mem view out
  rw [ite_eq_right choice,decide_eq_false choice]
  exact checkAge ha he (Nat.lt_of_not_ge choice) _ H13.follow mem view out goal now

private theorem calculate (ha : admitted e m a) (he : Entry m a) (big : ¬a.number < 5) (near : ¬Future a)
    (s8 : State) (H8 : Ready e a 8 s8) (mem : s8.mem.read8 = m)
    (view : get s8 0 = addr (a.view))
    (out : get s8 2 = addr (a.out))
    (prev : get s8 9 = addr (a.number-4))
    (now : get s8 10 = addr (a.current))
    : Runs e m a s8 (computeLog e a) := by
  let s9 := (put s8 9 (addr (a.number-4) <<< CommitteeKey.shift a.preset)).advancePC
  obtain ⟨step8,H9⟩ := logicalStep ha (s := s8) H8 9 (addr (a.number-4) <<< CommitteeKey.shift a.preset)
    (by decide) (by unfold lengthOf;decide) (lsl 9 9 (CommitteeKey.shift (shape a))) rfl (by
      rw [lantern_seen_size.lslStep _ _ _ _ _ (by cases shape a <;> decide) (by cases shape a <;> decide)]
      change (put s8 9 (get s8 9 <<< CommitteeKey.shift a.preset)).advancePC = _
      rw [prev])
    (Event.mk.injEq .. |>.mpr ⟨H8.pc,H8.sp,rfl,rfl⟩) rfl rfl
  let s10 := (put s9 9 (addr (target a))).advancePC
  obtain ⟨step9,H10⟩ := logicalStep ha (s := s9) H9 9 (addr (target a))
    (by decide) (by unfold lengthOf;decide) (immOp .SUB 9 9 1) rfl (by
      rw [immSub,← scaled he big];rfl)
    (Event.mk.injEq .. |>.mpr ⟨H9.pc,H9.sp,rfl,rfl⟩) rfl rfl
  have step10 : Fragment e s10 (s10.setPC (s10.pc + 8)) (quiet e 10) :=
    single ha.1 H10.mem.loaded H10.running H10.pc (by unfold lengthOf;decide)
    (.b 8) rfl rfl rfl (by simp only [Program.evalInst,execInstWithSvc]) (Event.mk.injEq .. |>.mpr ⟨H10.pc,H10.sp,rfl,rfl⟩)
  exact thenRun step8 (thenRun step9 (thenRun step10 (checkSlot ha he (before near) _ (H10.jump 8 rfl) mem view out rfl now)))

private theorem checkEpoch (ha : admitted e m a) (he : Entry m a) (big : ¬a.number < 5)
    (s4 : State) (H4 : Ready e a 4 s4) (mem : s4.mem.read8 = m)
    (view : get s4 0 = addr (a.view))
    (out : get s4 2 = addr (a.out))
    (num : get s4 9 = addr (a.number))
    (now : get s4 10 = addr (a.current))
    : Runs e m a s4 (checkLog e a) := by
  let s5 := (put s4 9 (addr (a.number-4))).advancePC
  obtain ⟨step4,H5⟩ := logicalStep ha (s := s4) H4 9 (addr (a.number-4))
    (by decide) (by unfold lengthOf;decide) (immOp .SUB 9 9 4) rfl (by
      rw [immSub,num,← subFour he big];rfl)
    (Event.mk.injEq .. |>.mpr ⟨H4.pc,H4.sp,rfl,rfl⟩) rfl rfl
  let s6 := (put s5 11 (addr (quarter a))).advancePC
  obtain ⟨step5,H6⟩ := logicalStep ha (s := s5) H5 11 (addr (quarter a))
    (by decide) (by unfold lengthOf;decide) (lsr 11 10 (CommitteeKey.shift (shape a))) rfl (by
      rw [lantern_seen_size.lsrStep _ _ _ _ _ (by cases shape a <;> decide)]
      change (put s5 11 (get s5 10 >>> CommitteeKey.shift a.preset)).advancePC = _
      rw [show get s5 10 = _ from now,divide he])
    (Event.mk.injEq .. |>.mpr ⟨H5.pc,H5.sp,rfl,rfl⟩) rfl rfl
  let s7 := (s6.setPState (AddWithCarry64 (get s6 11) (~~~(get s6 9)) true).2).advancePC
  have H7 := H6.flags (AddWithCarry64 (get s6 11) (~~~(get s6 9)) true).2
  have step6 : Fragment e s6 s7 (quiet e 6) :=
    single ha.1 H6.mem.loaded H6.running H6.pc (by unfold lengthOf;decide)
    (regOp .SUBS .xzr (r 11) (r 9)) rfl rfl rfl (cmpStep _ _ _ _) (Event.mk.injEq .. |>.mpr ⟨H6.pc,H6.sp,rfl,rfl⟩)
  have cond7 : ConditionHolds .CC s7.pstate = decide (Future a) := by
    change ConditionHolds _ (AddWithCarry64 (get s6 11) (~~~(get s6 9)) true).2 = _
    have := epochBound he
    rw [condLo,show get s6 11 = addr (quarter a) from rfl,show get s6 9 = addr (a.number-4) from rfl,
      addr_exact (quarterBound he),addr_exact (by omega)]
    rfl
  have step7 := single ha.1 H7.mem.loaded H7.running H7.pc (by unfold lengthOf;decide)
    (.bCond .CC 80) rfl rfl rfl (condBranch e.prog s7 _ 80 _ cond7) (Event.mk.injEq .. |>.mpr ⟨H7.pc,H7.sp,rfl,rfl⟩)
  refine thenRun step4 (thenRun step5 (thenRun step6 (thenRun step7 (?_))))
  by_cases choice : Future a
  · rw [ite_eq_left choice,decide_eq_true choice]
    exact noRoot ha he (noFuture choice) _ (H7.jump 80 rfl) mem view out
  rw [ite_eq_right choice,decide_eq_false choice]
  exact calculate ha he big choice _ H7.follow mem view out rfl now

private theorem genesisSlot (ha : admitted e m a) (he : Entry m a) (lo : a.number < 5)
    (s11 : State) (H11 : Ready e a 11 s11) (mem : s11.mem.read8 = m)
    (view : get s11 0 = addr (a.view))
    (out : get s11 2 = addr (a.out))
    (now : get s11 10 = addr (a.current))
    : Runs e m a s11 (earlyLog e a) := by
  let s12 := (put s11 9 (addr (target a))).advancePC
  obtain ⟨step11,H12⟩ := logicalStep ha (s := s11) H11 9 (addr (target a))
    (by decide) (by unfold lengthOf;decide) (movZ 9 0) rfl (by
      rw [movZStep,small lo];rfl)
    (Event.mk.injEq .. |>.mpr ⟨H11.pc,H11.sp,rfl,rfl⟩) rfl rfl
  exact thenRun step11 (checkSlot ha he (by rw [small lo];omega) s12 H12 mem view out rfl now)

theorem execution (e : Env) (m : Lantern.Reference.Memory) (a : Args)
    (he : Entry m a) (ha : admitted e m a) : Runs e m a e.state (footprint e a) := by
  let s0 := e.state
  have mem : s0.mem.read8 = m := funext ha.2.memory
  have v0 : get s0 0 = addr a.view := ha.2.argRegs 0 (by simp [argsList])
  have v1 : get s0 1 = addr a.epoch := ha.2.argRegs 1 (by simp [argsList])
  have out : get s0 2 = addr a.out := ha.2.argRegs 2 (by simp [argsList])
  have H0 : Ready e a 0 s0 := by
    refine ⟨?_,ha.2.running,⟨ha.2.loaded,fun _ => rfl,fun _ h => h⟩,rfl,rfl,fun _ _ _ => rfl⟩
    unfold s0 pcAt;rw [ha.2.pc,ha.1.offset]

  obtain ⟨step0,H1⟩ := readStep ha (s := s0) H0 9 1 0 (a.epoch) (by decide)
    (by unfold lengthOf;decide) rfl (by rw [v1,← BitVec.ofNat_add,Nat.add_zero]) (epochCell he).permit
  have read0 : u64At s0.mem.read8 (a.epoch) = a.number := by
    rw [mem];exact he.numberEq
  rw [read0] at step0 H1
  let s1 := (put s0 9 (addr (a.number))).advancePC
  obtain ⟨step1,H2⟩ := readStep ha (s := s1) H1 10 0 48 (a.view+48) (by decide)
    (by unfold lengthOf;decide) rfl (by rw [show get s1 0 = _ from v0,← BitVec.ofNat_add]) (fieldCell he 48 (by decide) (by decide)).permit
  have read1 : u64At s1.mem.read8 (a.view+48) = a.current := by
    change u64At s0.mem.read8 _ = _;rw [mem];exact he.currentEq
  rw [read1] at step1 H2
  let s2 := (put s1 10 (addr (a.current))).advancePC
  let s3 := (s2.setPState (AddWithCarry64 (get s2 9) (~~~(5 : BitVec 64)) true).2).advancePC
  have H3 := H2.flags (AddWithCarry64 (get s2 9) (~~~(5 : BitVec 64)) true).2
  have step2 : Fragment e s2 s3 (quiet e 2) :=
    single ha.1 H2.mem.loaded H2.running H2.pc (by unfold lengthOf;decide)
    (.addSubImm .W64 .SUBS .xzr (r 9) 5 false) rfl rfl rfl (kindCmp _ _ _) (Event.mk.injEq .. |>.mpr ⟨H2.pc,H2.sp,rfl,rfl⟩)
  have cond3 : ConditionHolds .CC s3.pstate = decide (a.number < 5) := by
    change ConditionHolds _ (AddWithCarry64 (get s2 9) (~~~(5 : BitVec 64)) true).2 = _
    rw [condLo,show get s2 9 = addr a.number from rfl,addr_exact (epochBound he)];rfl
  have step3 := single ha.1 H3.mem.loaded H3.running H3.pc (by unfold lengthOf;decide)
    (.bCond .CC 32) rfl rfl rfl (condBranch e.prog s3 _ 32 _ cond3) (Event.mk.injEq .. |>.mpr ⟨H3.pc,H3.sp,rfl,rfl⟩)
  refine thenRun step0 (thenRun step1 (thenRun step2 (thenRun step3 (?_))))
  by_cases choice : a.number < 5
  · rw [ite_eq_left choice,decide_eq_true choice]
    exact genesisSlot ha he choice _ (H3.jump 32 rfl) mem v0 out rfl
  rw [ite_eq_right choice,decide_eq_false choice]
  exact checkEpoch ha he choice _ H3.follow mem v0 out rfl rfl

end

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

abbrev ControlTrace := Lantern.Reference.CommitteeKey.ControlTrace machine controlExecution

theorem controlTrace : ControlTrace := by
  intro e₁ e₂ m₁ m₂ a f₁ f₂ pcs₁ pcs₂ he₁ he₂ ha₁ ha₂ hp _hm ex₁ ex₂
  obtain ⟨_, hw₁, _⟩ := execution e₁ m₁ a he₁ ha₁
  obtain ⟨_, hw₂, _⟩ := execution e₂ m₂ a he₂ ha₂
  obtain ⟨t₁, hx₁, rfl⟩ := ex₁
  obtain ⟨t₂, hx₂, rfl⟩ := ex₂
  rw [(DWalk.unique hx₁ hw₁).2, (DWalk.unique hx₂ hw₂).2]
  exact congrArg (List.map Event.pc) (sameLog (a := a) hp)

private def sampleArgs : Args :=
  ⟨.minimal,0x2000000,0x2002000,0x2011000,0,0⟩
private def sampleBase : Lantern.Reference.Address := 0x37b040
private def sampleProg : Program := .ofWords sampleBase (instWords .minimal).toList
private def sampleData (_p : Lantern.Reference.Address) : BitVec 8 :=
  0
private def sampleMem : Arm64.Memory := {
  cells := fun p => if sampleBase.toNat ≤ p.toNat ∧ p.toNat < sampleBase.toNat + 180 then
    some (some Perm.rx, (sampleProg).code[(p - sampleBase).toNat]!)
    else some (some Perm.rw, sampleData p)
}
private def sampleEnv : Env := {
  state := {
    pc := sampleBase
    sp := 0x3000000
    regs := ((RegFile.empty.write 0 (addr sampleArgs.view)).write 1 (addr sampleArgs.epoch)).write 2 (addr sampleArgs.out)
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
      | 0 | 1 | 2 => rfl
      | _ + 3 => change _ < 3 at hi; omega
    · intro q hq
      change 0x3000000 - 0 ≤ q.toNat ∧ q.toNat < 0x3000000 at hq
      omega
    · intro q hq h
      change Writable sampleArgs q at hq
      have hw : Within 0x2011020 64 q := hq
      unfold Within at hw
      change 0x37b040 ≤ q.toNat ∧ q.toNat < 0x37b040 + 180 at h
      omega
    · intro q hq
      change 0x3000000 - 0 ≤ q.toNat ∧ q.toNat < 0x3000000 at hq
      omega
    · intro q hq
      change Within 0x2000000 2232 q ∨ Within 0x2002000 8 q ∨ Within 0x2011000 96 q at hq
      unfold Within at hq
      exact ((samplePerm) q (by omega)).1
    · intro q hq
      change Writable sampleArgs q at hq
      have hw : Within 0x2011020 64 q := hq
      unfold Within at hw
      exact (samplePerm) q (by omega)

end Lantern.Proofs.ARM64.lantern_committee_key

namespace Lantern.ARM64.lantern_committee_key

abbrev machine := Lantern.Proofs.ARM64.lantern_committee_key.machine
abbrev stepBound := Lantern.Proofs.ARM64.lantern_committee_key.stepBound

theorem equal : Lantern.Reference.CommitteeKey.spec.Equal .arm64 stepBound machine :=
  Lantern.Proofs.ARM64.lantern_committee_key.equal

theorem publicTrace : Lantern.Reference.CommitteeKey.spec.PublicTrace machine :=
  Lantern.Proofs.ARM64.lantern_committee_key.publicTrace

theorem nonVacuity : ∃ e m a, Lantern.Reference.CommitteeKey.spec.entry m a ∧ machine.admissible e m a :=
  Lantern.Proofs.ARM64.lantern_committee_key.nonVacuity

theorem controlTrace : Lantern.Proofs.ARM64.lantern_committee_key.ControlTrace :=
  Lantern.Proofs.ARM64.lantern_committee_key.controlTrace

end Lantern.ARM64.lantern_committee_key
