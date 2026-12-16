import LanternProofs.ARM64.lantern_seen_size.TailOps
import LanternProofs.ARM64.lantern_store_size.Execution
import LanternReference.GetMaxPayloadGasLimit
import LanternProofs.ParticipationFlagUpdates
import LanternModels.ARM64.lantern_process_participation_flag_updatesImage
import LanternProofs.ARM64.lantern_app_store_slot.Loop

namespace Lantern.Proofs.ARM64.lantern_process_participation_flag_updates

open Arm64 Lantern.Contract Lantern.Models Lantern.Models.ARM64
open Lantern.Reference Lantern.Reference.ParticipationFlagUpdates
open Lantern.Proofs.ARM64.Contract Lantern.Proofs.ARM64.Helpers Lantern.Proofs.ARM64.Helpers.Mem
open Lantern.Proofs.ARM64.lantern_app_store_slot
  (r get put load movZ regOp retInst event loadStep movZStep immOp subResult cmpStep subC subZ addRegStep subRegStep retStep
    getPutSame getPutOther getNext getPc pcAt advancePcAt pcForward)

set_option linter.unusedSimpArgs false
set_option maxHeartbeats 2400000
set_option maxRecDepth 6144

private abbrev contract := spec


abbrev stepBound (m : Lantern.Reference.Memory) (a : Args) := 28+6*blocks8 (flags m a)+4*blocks8 (size m a)

def words (p : Preset) := match p with
  | .mainnet => lantern_process_participation_flag_updates.words0
  | .minimal => lantern_process_participation_flag_updates.words1

private abbrev field (dst base : Nat) (off : BitVec 64) : Instr :=
  .ldr .W64 .X64 false (r dst) (.Offset (r base) off)


private abbrev publish (src : Reg) (base : Nat) (off : BitVec 64) : Instr :=
  .str .X64 src (.Offset (r base) off)
private abbrev high (dst n : Nat) : Instr :=
  .addSubImm .W64 .ADD (r dst) (r 0) (BitVec.ofNat 12 (n/4096)) true
private abbrev shr3 (dst : Nat) : Instr := .bitfield .W64 .UBFM (r dst) (r dst) 3 63
private abbrev move : Instr := .logicalShift .W64 .ORR (r 8) .xzr (r 6) .LSL 0

def instrs (p : Preset) : Array Instr :=
  #[high 4 (head p),field 5 4 (addr (head p%4096)),
    field 6 4 (addr (head p%4096+16)),field 7 4 (addr (head p%4096+24)),
    regOp .SUB (r 8) (r 6) (r 5),regOp .SUBS .xzr (r 8) (r 7),
    .bCond .CC 124,high 9 (validators p),
    field 9 9 (addr (validators p%4096)),field 8 4 (addr (head p%4096+160)),
    regOp .SUB (r 8) (r 8) (r 6),regOp .SUBS .xzr (r 8) (r 9),
    .bCond .CC 100,publish (r 7) 4 (addr (head p%4096+8)),
    publish (r 9) 4 (addr (head p%4096+24)),regOp .ADD (r 5) (r 0) (r 5),
    regOp .ADD (r 6) (r 0) (r 6),immOp .ADD 7 7 7,
    shr3 7,move,
    .cbz .W64 false (r 7) 28,field 10 8 0,
    publish (r 10) 5 0,immOp .ADD 5 5 8,
    immOp .ADD 8 8 8,immOp .SUB 7 7 1,
    .cbz .W64 true (r 7) (-20),immOp .ADD 9 9 7,
    shr3 9,.cbz .W64 false (r 9) 20,
    publish .xzr 6 0,immOp .ADD 6 6 8,
    immOp .SUB 9 9 1,.cbz .W64 true (r 9) (-12),
    publish .xzr 3 0,movZ 0 0,
    retInst,movZ 0 1,
    retInst]

theorem decoded (p : Preset) (i : Fin 39) : decode (words p)[i.val]! = some (instrs p)[i.val]! := by
  cases p <;> decide +revert

def program (e : Env) (p : Preset) : Program := .ofWords e.base (words p).toList

structure Image (e : Env) (p : Preset) : Prop where
  offset : e.entryOffset = 0
  size : e.textBytes = 156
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
    (placed : e.prog.CodeLoaded s.mem) {i : Fin 39} (pc : s.pc = pcAt e i.val) :
    e.prog.fetchMem s.mem s.pc = some (instrs p)[i.val]! := by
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
  have hsize : e.prog.code.length = 156 := by
    rw [h.prog, program, ofWords_code_length]
    cases p <;> decide
  have hbase : e.prog.base = e.base := by rw [h.prog, program]; rfl
  have hout : ¬Within out 8 (e.prog.base + addr i) := fun hw => by
    apply apart _ hw
    rw [hbase, hsize] at hfit
    have hi' : i < 156 := hsize ▸ hi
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

private theorem one {e : Env} {s t : State} {ev : Event} {i : Fin 39}
    {p : Preset} (hi : Image e p) (hc : e.prog.CodeLoaded s.mem) (hr : s.status = .Running)
    (hp : s.pc = pcAt e i.val) (noRet : isReturn (instrs p)[i.val]! = false)
    (noCall : isCall (instrs p)[i.val]! = false)
    (step : e.prog.evalInst (instrs p)[i.val]! s = t)
    (observed : event (instrs p)[i.val]! s = ev) : Fragment e s t ev := by
  intro f events walk
  have hw := dwalk_flat_step (prog := e.prog) (mkEv := e.mkEvent) (t := f) (evs := events)
    hr (fetch hi hc hp) noRet noCall
  rw [step, show e.mkEvent (instrs p)[i.val]! s = ev by rw [hi.mkEvent, observed]] at hw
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
    (hi : i < 39) (op : (instrs a.preset)[i]! = field dst base (addr off))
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
    (hi : i < 39) (op : Instr) (hw : (instrs a.preset)[i]! = op)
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
    (k : Nat) (src : Reg) (base off p n : Nat) (small : k < 39) (pc : b.pc = pcAt e k)
    (op : (instrs a.preset)[k]! = publish src base (addr off)) (ptr : get b base + addr off = addr p)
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
    {s : State} {k : Nat} (h : Ready e a k s) (src : Reg) (base off p n : Nat) (small : k < 39)
    (op : (instrs a.preset)[k]! = publish src base (addr off))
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

private theorem finish0 {e : Env} {a : Args} {m : Lantern.Reference.Memory}
    (ha : admitted e m a) (b : State) (h : Ready e a 35 b)
    (ok : Post m a 0 b.mem.read8) : Runs e m a b [quiet e 35, quiet e 36] := by
  have pc := h.pc
  have loaded : e.prog.CodeLoaded b.mem := h.mem.loaded
  let d := (put b 0 0).advancePC
  let f := d.setPC (ret e)
  have pd : d.pc = pcAt e 36 := advancePcAt (s := put b 0 0) pc
  have saved (k : Nat) (lo : 18 ≤ k) (up : k ≤ 30) : get d k = get e.state k := by
    have same : get b k = get b k := rfl
    simp only [d,getNext,getPutOther _ _ _ _ (apartReg lo up (by decide : 0 < 18)),same]
    exact h.saved k lo up
  have last : e.prog.evalInst retInst d = f := by
    rw [retStep,saved 30 (by decide) (by decide)]
    rfl
  have fetched := fetch (s := d) (i := ⟨36,by decide⟩) ha.1 loaded pd
  change _ = some retInst at fetched
  have done := DWalk.last (s := d) (prog := e.prog) (mkEv := e.mkEvent) h.running
    fetched (by rfl) (by rw [last]; exact h.running)
  have obs : e.mkEvent retInst d = quiet e 36 := by
    rw [ha.1.mkEvent]
    exact Event.mk.injEq .. |>.mpr ⟨pd,h.sp,rfl,rfl⟩
  rw [last,obs] at done

  have third : Fragment e b d (quiet e 35) :=
    one (s := b) (i := ⟨35,by decide⟩) ha.1 loaded h.running pc rfl rfl
      (movZStep e.prog b 0 0) (Event.mk.injEq .. |>.mpr ⟨pc,h.sp,rfl,rfl⟩)
  refine ⟨f,third _ _ done,⟨⟨⟨rfl,h.sp,?_,?_⟩,h.fp⟩,h.running,?_,?_⟩,?_⟩
  · intro j lo up
    exact saved j (by omega) (by omega)
  · exact saved 18 (by decide) (by decide)
  · exact h.mem.perm
  · exact h.mem.lazyOk
  · simp only [f,d,getPc,getNext,getPutSame _ 0 _ (by decide)]
    exact ok

private theorem finish1 {e : Env} {a : Args} {m : Lantern.Reference.Memory}
    (ha : admitted e m a) (b : State) (h : Ready e a 37 b)
    (ok : Post m a 1 b.mem.read8) : Runs e m a b [quiet e 37, quiet e 38] := by
  have pc := h.pc
  have loaded : e.prog.CodeLoaded b.mem := h.mem.loaded
  let d := (put b 0 1).advancePC
  let f := d.setPC (ret e)
  have pd : d.pc = pcAt e 38 := advancePcAt (s := put b 0 1) pc
  have saved (k : Nat) (lo : 18 ≤ k) (up : k ≤ 30) : get d k = get e.state k := by
    have same : get b k = get b k := rfl
    simp only [d,getNext,getPutOther _ _ _ _ (apartReg lo up (by decide : 0 < 18)),same]
    exact h.saved k lo up
  have last : e.prog.evalInst retInst d = f := by
    rw [retStep,saved 30 (by decide) (by decide)]
    rfl
  have fetched := fetch (s := d) (i := ⟨38,by decide⟩) ha.1 loaded pd
  change _ = some retInst at fetched
  have done := DWalk.last (s := d) (prog := e.prog) (mkEv := e.mkEvent) h.running
    fetched (by rfl) (by rw [last]; exact h.running)
  have obs : e.mkEvent retInst d = quiet e 38 := by
    rw [ha.1.mkEvent]
    exact Event.mk.injEq .. |>.mpr ⟨pd,h.sp,rfl,rfl⟩
  rw [last,obs] at done

  have third : Fragment e b d (quiet e 37) :=
    one (s := b) (i := ⟨37,by decide⟩) ha.1 loaded h.running pc rfl rfl
      (movZStep e.prog b 0 1) (Event.mk.injEq .. |>.mpr ⟨pc,h.sp,rfl,rfl⟩)
  refine ⟨f,third _ _ done,⟨⟨⟨rfl,h.sp,?_,?_⟩,h.fp⟩,h.running,?_,?_⟩,?_⟩
  · intro j lo up
    exact saved j (by omega) (by omega)
  · exact saved 18 (by decide) (by decide)
  · exact h.mem.perm
  · exact h.mem.lazyOk
  · simp only [f,d,getPc,getNext,getPutSame _ 0 _ (by decide)]
    exact ok


def endLog (e : Env) (a : Args) := writeLog e 34 (a.out) :: quiet e 35 ::
    quiet e 36 :: []

def clearLog (e : Env) (m : Lantern.Reference.Memory) (a : Args) (j : Nat) : Nat → List Event
  | 0 => endLog e a
  | n+1 => writeLog e 30 (curr m a+j) :: quiet e 31 ::
    quiet e 32 :: quiet e 33 :: clearLog e m a (j+8) n

def resetLog (e : Env) (m : Lantern.Reference.Memory) (a : Args) :=
  quiet e 27 ::
    quiet e 28 :: quiet e 29 :: clearLog e m a 0 (blocks8 (size m a))

def loopLog (e : Env) (m : Lantern.Reference.Memory) (a : Args) (j : Nat) : Nat → List Event
  | 0 => resetLog e m a
  | n+1 => readLog e 21 (curr m a+j) :: writeLog e 22 (prev m a+j) :: quiet e 23 ::
    quiet e 24 :: quiet e 25 :: quiet e 26 :: loopLog e m a (j+8) n

def copyLog (e : Env) (m : Lantern.Reference.Memory) (a : Args) :=
  writeLog e 13 (prevCount a) :: writeLog e 14 (currCount a) :: quiet e 15 ::
    quiet e 16 :: quiet e 17 :: quiet e 18 :: quiet e 19 ::
    quiet e 20 :: loopLog e m a 0 (blocks8 (flags m a))

def missLog (e : Env) := [quiet e 37,quiet e 38]

def roomLog (e : Env) (m : Lantern.Reference.Memory) (a : Args) :=
  quiet e 7 ::
    readLog e 8 (a.state+validators a.preset) :: readLog e 9 (a.state+head a.preset+160) :: quiet e 10 :: quiet e 11 ::
    quiet e 12 :: if nextOff m a - currOff m a < size m a then missLog e else copyLog e m a

def footprint (e : Env) (m : Lantern.Reference.Memory) (a : Args) :=
  quiet e 0 :: readLog e 1 (a.state+head a.preset) :: readLog e 2 (a.state+head a.preset+16) :: readLog e 3 (a.state+head a.preset+24) ::
    quiet e 4 :: quiet e 5 :: quiet e 6 :: if currOff m a - prevOff m a < flags m a then missLog e else roomLog e m a

private theorem predecessor (n : Nat) : addr (n+1) - 1 = addr n := by
  unfold addr
  rw [BitVec.ofNat_add]
  exact BitVec.add_sub_cancel ..

private theorem nz {n : Nat} (h : n < 2^64) : addr n ≠ 0 ↔ n ≠ 0 := by
  rw [Ne,← BitVec.toNat_inj,BitVec.toNat_ofNat,Nat.mod_eq_of_lt h,show (0 : Lantern.Reference.Address).toNat = 0 from rfl]

private theorem rounded {n : Nat} (h : n+7 < 2^64) : addr (n+7) >>> 3 = addr (blocks8 n) := by
  apply BitVec.eq_of_toNat_eq
  simp only [BitVec.toNat_ushiftRight,BitVec.toNat_ofNat,Nat.mod_eq_of_lt h,Nat.shiftRight_eq_div_pow,blocks8]
  rw [Nat.mod_eq_of_lt (show (n+7)/8 < 2^64 by omega)]

private theorem moveEq (p : Program) (s : State) :
    p.evalInst move s = (put s 8 (get s 6)).advancePC := by
  simp [move,Program.evalInst,execInstWithSvc,execLogicalShift,evalLogical,
    shiftVal,shift64,State.writeReg,State.readReg,show s.readReg64 .xzr = 0#64 from rfl]
  <;> rfl

private theorem done {e : Env} {m : Lantern.Reference.Memory} {a : Args}
    (he : Entry m a) (ha : admitted e m a) (hit : sufficient m a)
    (s34 : State) (H34 : Ready e a 34 s34)
    (pref : Prefix m a (8*blocks8 (flags m a)) (8*blocks8 (size m a)) s34.mem.read8) :
    Runs e m a s34 (endLog e a) := by
  obtain ⟨s35,step34,H35,w,_⟩ := storeNext ha (s := s34) H34 .xzr 3 0 a.out 0
    (by decide) rfl (by rw [H34.out,BitVec.add_zero]) rfl (by decide) he.outFits (fun _ r => .inl r)
  have ok := pref.finish he hit (by unfold blocks8;omega) (by unfold blocks8;omega) w
  obtain ⟨f,walk,post⟩ := finish0 ha _ H35 ok
  exact ⟨f,step34 _ _ (walk),post⟩

private theorem clearLoop {e : Env} {m : Lantern.Reference.Memory} {a : Args}
    (he : Entry m a) (ha : admitted e m a) (hit : sufficient m a)
    (n j : Nat) (lim : j+8*(n+1) = 8*blocks8 (size m a))
    (s30 : State) (H30 : Ready e a 30 s30)
    (pref : Prefix m a (8*blocks8 (flags m a)) j s30.mem.read8)
    (ptr : get s30 6 = addr (curr m a+j)) (cnt : get s30 9 = addr (n+1)) :
    Runs e m a s30 (clearLog e m a j (n+1)) := by
  induction n using Nat.strongRecOn generalizing j s30 with
  | ind n ih =>
  rw [clearLog]
  have h := bounds he hit
  have inside : Inside a (curr m a+j) 8 := currInside h (.inr (by omega))
  obtain ⟨s31,step30,H31,w,keep⟩ := storeNext ha (s := s30) H30 .xzr 6 0 (curr m a+j) 0
    (by decide) rfl (by rw [ptr,BitVec.add_zero]) rfl (by decide) (inside.fits he) inside.wr
  have next := pref.clearWord h (Nat.le_refl _) (by omega) w
  let s32 := (put s31 6 (addr (curr m a+j+8))).advancePC
  obtain ⟨step31,H32⟩ := logicalStep ha (s := s31) H31 6 (addr (curr m a+j+8))
    (by decide) (by decide) (immOp .ADD 6 6 8) rfl (by
      change (put s31 6 (AddWithCarry64 (get s31 6) 8 false).1).advancePC = _
      rw [addWithCarry64_false_res]
      have h : get s31 6 = addr (curr m a+j) := by rw [keep,ptr]
      rw [h];simp only [addr,BitVec.ofNat_add];rfl)
    (Event.mk.injEq .. |>.mpr ⟨H31.pc,H31.sp,rfl,rfl⟩) rfl rfl
  let s33 := (put s32 9 (addr n)).advancePC
  obtain ⟨step32,H33⟩ := logicalStep ha (s := s32) H32 9 (addr n)
    (by decide) (by decide) (immOp .SUB 9 9 1) rfl (by
      change (put s32 9 (AddWithCarry64 (get s32 9) (~~~1) true).1).advancePC = _
      rw [subResult]
      have h : get s32 9 = addr (n+1) := by simp (config := {decide := true}) only [s32, getNext, getPutSame, getPutOther, getPc, getPS, keep, cnt] <;> rfl
      rw [h,predecessor])
    (Event.mk.injEq .. |>.mpr ⟨H32.pc,H32.sp,rfl,rfl⟩) rfl rfl
  have cn : get s33 9 = addr n := by simp (config := {decide := true}) only [s33, getNext, getPutSame, getPutOther, getPc, getPS] <;> rfl
  have step33 : Fragment e s33
      (if addr n ≠ 0 then s33.setPC (s33.pc+(-12)) else s33.advancePC) (quiet e 33) :=
    one (s := s33) (i := ⟨33,by decide⟩) ha.1 H33.mem.loaded H33.running H33.pc
      rfl rfl (by
        change (if !(get s33 9 == 0) then s33.setPC (s33.pc+(-12)) else s33.advancePC) = _
        simp only [cn, Bool.not_eq_true', beq_eq_false_iff_ne] <;> rfl)
      (Event.mk.injEq .. |>.mpr ⟨H33.pc,H33.sp,rfl,rfl⟩)
  have rest : Runs e m a (if addr n ≠ 0 then s33.setPC (s33.pc+(-12)) else s33.advancePC)
      (clearLog e m a (j+8) n) := by
    cases n with
    | zero =>
      rw [ite_eq_right (by decide),clearLog]
      apply done he ha hit _ H33.follow
      rw [← lim]
      exact next
    | succ k =>
      have ub := small h
      unfold blocks8 at lim
      rw [ite_eq_left ((nz (by omega)).mpr (by omega))]
      apply ih k (by omega) (j+8) (by unfold blocks8;omega) _ (H33.jump (-12) (by decide)) next
      · simp (config := {decide := true}) only [s33, s32, getNext, getPutSame, getPutOther, getPc, getPS, Nat.add_assoc] <;> rfl
      · simp (config := {decide := true}) only [getPc,s33,getNext,getPutSame]
  obtain ⟨f,walk,post⟩ := rest
  exact ⟨f,step30 _ _ (step31 _ _ (step32 _ _ (step33 _ _ (walk)))),post⟩

private theorem reset {e : Env} {m : Lantern.Reference.Memory} {a : Args}
    (he : Entry m a) (ha : admitted e m a) (hit : sufficient m a)
    (s27 : State) (H27 : Ready e a 27 s27)
    (pref : Prefix m a (8*blocks8 (flags m a)) 0 s27.mem.read8)
    (ptr : get s27 6 = addr (curr m a)) (cnt : get s27 9 = addr (size m a)) :
    Runs e m a s27 (resetLog e m a) := by
  unfold resetLog
  have ub := (small (bounds he hit)).2
  let s28 := (put s27 9 (addr (size m a+7))).advancePC
  obtain ⟨step27,H28⟩ := logicalStep ha (s := s27) H27 9 (addr (size m a+7))
    (by decide) (by decide) (immOp .ADD 9 9 7) rfl (by
      change (put s27 9 (AddWithCarry64 (get s27 9) 7 false).1).advancePC = _
      rw [addWithCarry64_false_res]
      have h : get s27 9 = addr (size m a) := by exact cnt
      rw [h];simp only [addr,BitVec.ofNat_add];rfl)
    (Event.mk.injEq .. |>.mpr ⟨H27.pc,H27.sp,rfl,rfl⟩) rfl rfl
  let s29 := (put s28 9 (addr (blocks8 (size m a)))).advancePC
  obtain ⟨step28,H29⟩ := logicalStep ha (s := s28) H28 9 (addr (blocks8 (size m a)))
    (by decide) (by decide) (shr3 9) rfl (by
      change (put s28 9 (get s28 9 >>> 3)).advancePC = _
      simp (config := {decide := true}) only [s28, getNext, getPutSame, getPutOther, getPc, getPS, rounded ub] <;> rfl)
    (Event.mk.injEq .. |>.mpr ⟨H28.pc,H28.sp,rfl,rfl⟩) rfl rfl
  have cn : get s29 9 = addr (blocks8 (size m a)) := by simp (config := {decide := true}) only [s29, s28, getNext, getPutSame, getPutOther, getPc, getPS] <;> rfl
  have step29 : Fragment e s29 (e.prog.evalInst (.cbz .W64 false (r 9) 20) s29) (quiet e 29) :=
    one (s := s29) (i := ⟨29,by decide⟩) ha.1 H29.mem.loaded H29.running H29.pc
      rfl rfl rfl (Event.mk.injEq .. |>.mpr ⟨H29.pc,H29.sp,rfl,rfl⟩)
  have br29 : e.prog.evalInst (.cbz .W64 false (r 9) 20) s29 =
      if blocks8 (size m a) = 0 then s29.setPC (s29.pc+20) else s29.advancePC := by
    change (if get s29 9 == 0 then s29.setPC (s29.pc+20) else s29.advancePC) = _
    simp only [cn,beq_iff_eq,← BitVec.toNat_inj,BitVec.toNat_ofNat,
      Nat.mod_eq_of_lt (show blocks8 (size m a) < 2^64 by unfold blocks8;omega),
      show (0 : Lantern.Reference.Address).toNat = 0 from rfl]
  rw [br29] at step29
  cases eq : blocks8 (size m a) with
  | zero =>
    rw [ite_eq_left (eq)] at step29
    let s34 := s29.setPC (s29.pc+(20))
    have H34 : Ready e a 34 s34 := H29.jump (20) (by decide)
    rw [clearLog]
    have rest := done he ha hit _ H34 (by rw [eq];exact pref)
    obtain ⟨f,walk,post⟩ := rest
    exact ⟨f,step27 _ _ (step28 _ _ (step29 _ _ (walk))),post⟩
  | succ n =>
    rw [ite_eq_right (show ¬blocks8 (size m a) = 0 by omega)] at step29
    let s30 := s29.advancePC
    have H30 : Ready e a 30 s30 := H29.follow
    have rest := clearLoop he ha hit n 0 (by rw [eq,Nat.zero_add]) _ H30 pref
      (by simp (config := {decide := true}) only [s30, s29, s28, getNext, getPutSame, getPutOther, getPc, getPS, ptr, Nat.add_zero] <;> rfl) (by simp only [s30,getNext,cn,eq])
    obtain ⟨f,walk,post⟩ := rest
    exact ⟨f,step27 _ _ (step28 _ _ (step29 _ _ (walk))),post⟩

private theorem copyLoop {e : Env} {m : Lantern.Reference.Memory} {a : Args}
    (he : Entry m a) (ha : admitted e m a) (hit : sufficient m a)
    (n j : Nat) (lim : j+8*(n+1) = 8*blocks8 (flags m a))
    (s21 : State) (H21 : Ready e a 21 s21)
    (pref : Prefix m a j 0 s21.mem.read8) (ptr : get s21 5 = addr (prev m a+j))
    (src : get s21 8 = addr (curr m a+j)) (cnt : get s21 7 = addr (n+1))
    (orig : get s21 6 = addr (curr m a)) (nv : get s21 9 = addr (size m a)) :
    Runs e m a s21 (loopLog e m a j (n+1)) := by
  induction n using Nat.strongRecOn generalizing j s21 with
  | ind n ih =>
  rw [loopLog]
  have h := bounds he hit
  have inside : Inside a (curr m a+j) 8 := currInside h (.inl (by omega))
  have dst : Inside a (prev m a+j) 8 := prevInside h (by omega)
  obtain ⟨step21,H22⟩ := readStep ha (s := s21) H21 10 8 0 (curr m a+j)
    (by decide) (by decide) rfl (by rw [src,BitVec.add_zero]) (fun _ hj => inside.atByte he hj)
  let s22 := (put s21 10 (addr (u64At s21.mem.read8 (curr m a+j)))).advancePC
  obtain ⟨s23,step22,H23,w,keep⟩ := storeNext ha (s := s22) H22 (r 10) 5 0 (prev m a+j)
    (u64At s21.mem.read8 (curr m a+j)) (by decide) rfl
    (by simp (config := {decide := true}) only [s22, getNext, getPutSame, getPutOther, getPc, getPS, ptr, BitVec.add_zero] <;> rfl)
    (by change get s22 10 = _;simp (config := {decide := true}) only [s22, getNext, getPutSame, getPutOther, getPc, getPS] <;> rfl)
    (u64At_lt ..) (dst.fits he) dst.wr
  have next := pref.copyWord h (by omega) w
  let s24 := (put s23 5 (addr (prev m a+j+8))).advancePC
  obtain ⟨step23,H24⟩ := logicalStep ha (s := s23) H23 5 (addr (prev m a+j+8))
    (by decide) (by decide) (immOp .ADD 5 5 8) rfl (by
      change (put s23 5 (AddWithCarry64 (get s23 5) 8 false).1).advancePC = _
      rw [addWithCarry64_false_res]
      have h : get s23 5 = addr (prev m a+j) := by simp (config := {decide := true}) only [s22, getNext, getPutSame, getPutOther, getPc, getPS, keep, ptr] <;> rfl
      rw [h];simp only [addr,BitVec.ofNat_add];rfl)
    (Event.mk.injEq .. |>.mpr ⟨H23.pc,H23.sp,rfl,rfl⟩) rfl rfl
  let s25 := (put s24 8 (addr (curr m a+j+8))).advancePC
  obtain ⟨step24,H25⟩ := logicalStep ha (s := s24) H24 8 (addr (curr m a+j+8))
    (by decide) (by decide) (immOp .ADD 8 8 8) rfl (by
      change (put s24 8 (AddWithCarry64 (get s24 8) 8 false).1).advancePC = _
      rw [addWithCarry64_false_res]
      have h : get s24 8 = addr (curr m a+j) := by simp (config := {decide := true}) only [s24, getNext, getPutSame, getPutOther, getPc, getPS, keep, s22, src] <;> rfl
      rw [h];simp only [addr,BitVec.ofNat_add];rfl)
    (Event.mk.injEq .. |>.mpr ⟨H24.pc,H24.sp,rfl,rfl⟩) rfl rfl
  let s26 := (put s25 7 (addr n)).advancePC
  obtain ⟨step25,H26⟩ := logicalStep ha (s := s25) H25 7 (addr n)
    (by decide) (by decide) (immOp .SUB 7 7 1) rfl (by
      change (put s25 7 (AddWithCarry64 (get s25 7) (~~~1) true).1).advancePC = _
      rw [subResult]
      have h : get s25 7 = addr (n+1) := by simp (config := {decide := true}) only [s25, s24, getNext, getPutSame, getPutOther, getPc, getPS, keep, s22, cnt] <;> rfl
      rw [h,predecessor])
    (Event.mk.injEq .. |>.mpr ⟨H25.pc,H25.sp,rfl,rfl⟩) rfl rfl
  have cn : get s26 7 = addr n := by simp (config := {decide := true}) only [s26, getNext, getPutSame, getPutOther, getPc, getPS] <;> rfl
  have step26 : Fragment e s26
      (if addr n ≠ 0 then s26.setPC (s26.pc+(-20)) else s26.advancePC) (quiet e 26) :=
    one (s := s26) (i := ⟨26,by decide⟩) ha.1 H26.mem.loaded H26.running H26.pc
      rfl rfl (by
        change (if !(get s26 7 == 0) then s26.setPC (s26.pc+(-20)) else s26.advancePC) = _
        simp only [cn, Bool.not_eq_true', beq_eq_false_iff_ne] <;> rfl)
      (Event.mk.injEq .. |>.mpr ⟨H26.pc,H26.sp,rfl,rfl⟩)
  have rest : Runs e m a (if addr n ≠ 0 then s26.setPC (s26.pc+(-20)) else s26.advancePC)
      (loopLog e m a (j+8) n) := by
    cases n with
    | zero =>
      rw [ite_eq_right (by decide),loopLog]
      apply reset he ha hit _ H26.follow (by rw [← lim];exact next)
      · simp (config := {decide := true}) only [s26, s25, s24, getNext, getPutSame, getPutOther, getPc, getPS, keep, s22, orig] <;> rfl
      · simp (config := {decide := true}) only [s26, s25, s24, getNext, getPutSame, getPutOther, getPc, getPS, keep, s22, nv] <;> rfl
    | succ k =>
      have ub := small h
      unfold blocks8 at lim
      rw [ite_eq_left ((nz (by omega)).mpr (by omega))]
      apply ih k (by omega) (j+8) (by unfold blocks8;omega) _ (H26.jump (-20) (by decide)) next
      · simp (config := {decide := true}) only [s26, s25, s24, getNext, getPutSame, getPutOther, getPc, getPS, keep, s22, Nat.add_assoc] <;> rfl
      · simp (config := {decide := true}) only [s26, s25, s24, getNext, getPutSame, getPutOther, getPc, getPS, keep, s22, Nat.add_assoc] <;> rfl
      · simp (config := {decide := true}) only [s26, s25, s24, getNext, getPutSame, getPutOther, getPc, getPS, keep, s22, cn] <;> rfl
      · simp (config := {decide := true}) only [s26, s25, s24, getNext, getPutSame, getPutOther, getPc, getPS, keep, s22, orig] <;> rfl
      · simp (config := {decide := true}) only [s26, s25, s24, getNext, getPutSame, getPutOther, getPc, getPS, keep, s22, nv] <;> rfl
  obtain ⟨f,walk,post⟩ := rest
  exact ⟨f,step21 _ _ (step22 _ _ (step23 _ _ (step24 _ _ (step25 _ _ (step26 _ _ (walk)))))),post⟩

private theorem copy {e : Env} {m : Lantern.Reference.Memory} {a : Args}
    (he : Entry m a) (ha : admitted e m a) (hit : sufficient m a)
    (s13 : State) (H13 : Ready e a 13 s13) (mem : s13.mem.read8 = m)
    (base : get s13 4 = addr (a.state+head a.preset/4096*4096))
    (pr : get s13 5 = addr (prevOff m a)) (cu : get s13 6 = addr (currOff m a))
    (nc : get s13 7 = addr (flags m a)) (nv : get s13 9 = addr (size m a)) :
    Runs e m a s13 (copyLog e m a) := by
  unfold copyLog
  have ub := (small (bounds he hit)).1
  have pi : Inside a (prevCount a) 8 := fixedInside he (by unfold prevCount;omega)
  have ci : Inside a (currCount a) 8 := fixedInside he (by unfold currCount;omega)
  obtain ⟨s14,step13,H14,w1,k14⟩ := storeNext ha (s := s13) H13 (r 7) 4 (head a.preset%4096+8)
    (prevCount a) (flags m a) (by decide) rfl
    (by rw [base,← BitVec.ofNat_add];unfold prevCount;congr 1;omega)
    nc (u64At_lt ..) (pi.fits he) pi.wr
  obtain ⟨s15,step14,H15,w2,k15⟩ := storeNext ha (s := s14) H14 (r 9) 4 (head a.preset%4096+24)
    (currCount a) (size m a) (by decide) rfl
    (by rw [k14,base,← BitVec.ofNat_add];unfold currCount;congr 1;omega)
    (by change get s14 9 = _;rw [k14,nv]) (u64At_lt ..) (ci.fits he) ci.wr
  rw [mem] at w1
  have pref := start he w1 w2
  let s16 := (put s15 5 (addr (prev m a))).advancePC
  obtain ⟨step15,H16⟩ := logicalStep ha (s := s15) H15 5 (addr (prev m a))
    (by decide) (by decide) (regOp .ADD (r 5) (r 0) (r 5)) rfl (by
      rw [addRegStep,H15.right]
      have t : get s15 5 = addr (prevOff m a) := by rw [k15,k14,pr]
      rw [t,← BitVec.ofNat_add];rfl)
    (Event.mk.injEq .. |>.mpr ⟨H15.pc,H15.sp,rfl,rfl⟩) rfl rfl
  let s17 := (put s16 6 (addr (curr m a))).advancePC
  obtain ⟨step16,H17⟩ := logicalStep ha (s := s16) H16 6 (addr (curr m a))
    (by decide) (by decide) (regOp .ADD (r 6) (r 0) (r 6)) rfl (by
      rw [addRegStep,H16.right]
      have t : get s16 6 = addr (currOff m a) := by simp (config := {decide := true}) only [s16, getNext, getPutSame, getPutOther, getPc, getPS, k15, k14, cu] <;> rfl
      rw [t,← BitVec.ofNat_add];rfl)
    (Event.mk.injEq .. |>.mpr ⟨H16.pc,H16.sp,rfl,rfl⟩) rfl rfl
  let s18 := (put s17 7 (addr (flags m a+7))).advancePC
  obtain ⟨step17,H18⟩ := logicalStep ha (s := s17) H17 7 (addr (flags m a+7))
    (by decide) (by decide) (immOp .ADD 7 7 7) rfl (by
      change (put s17 7 (AddWithCarry64 (get s17 7) 7 false).1).advancePC = _
      rw [addWithCarry64_false_res]
      have h : get s17 7 = addr (flags m a) := by simp (config := {decide := true}) only [s17, s16, getNext, getPutSame, getPutOther, getPc, getPS, k15, k14, nc] <;> rfl
      rw [h];simp only [addr,BitVec.ofNat_add];rfl)
    (Event.mk.injEq .. |>.mpr ⟨H17.pc,H17.sp,rfl,rfl⟩) rfl rfl
  let s19 := (put s18 7 (addr (blocks8 (flags m a)))).advancePC
  obtain ⟨step18,H19⟩ := logicalStep ha (s := s18) H18 7 (addr (blocks8 (flags m a)))
    (by decide) (by decide) (shr3 7) rfl (by
      change (put s18 7 (get s18 7 >>> 3)).advancePC = _
      simp (config := {decide := true}) only [s18, getNext, getPutSame, getPutOther, getPc, getPS, rounded ub] <;> rfl)
    (Event.mk.injEq .. |>.mpr ⟨H18.pc,H18.sp,rfl,rfl⟩) rfl rfl
  let s20 := (put s19 8 (addr (curr m a))).advancePC
  obtain ⟨step19,H20⟩ := logicalStep ha (s := s19) H19 8 (addr (curr m a))
    (by decide) (by decide) (move) rfl (by
      rw [moveEq]; simp (config := {decide := true}) only [s19, s18, s17, s16, getNext, getPutSame, getPutOther, getPc, getPS] <;> rfl)
    (Event.mk.injEq .. |>.mpr ⟨H19.pc,H19.sp,rfl,rfl⟩) rfl rfl
  have cn : get s20 7 = addr (blocks8 (flags m a)) := by simp (config := {decide := true}) only [s20, s19, getNext, getPutSame, getPutOther, getPc, getPS] <;> rfl
  have step20 : Fragment e s20 (e.prog.evalInst (.cbz .W64 false (r 7) 28) s20) (quiet e 20) :=
    one (s := s20) (i := ⟨20,by decide⟩) ha.1 H20.mem.loaded H20.running H20.pc
      rfl rfl rfl (Event.mk.injEq .. |>.mpr ⟨H20.pc,H20.sp,rfl,rfl⟩)
  have br20 : e.prog.evalInst (.cbz .W64 false (r 7) 28) s20 =
      if blocks8 (flags m a) = 0 then s20.setPC (s20.pc+28) else s20.advancePC := by
    change (if get s20 7 == 0 then s20.setPC (s20.pc+28) else s20.advancePC) = _
    simp only [cn,beq_iff_eq,← BitVec.toNat_inj,BitVec.toNat_ofNat,
      Nat.mod_eq_of_lt (show blocks8 (flags m a) < 2^64 by unfold blocks8;omega),
      show (0 : Lantern.Reference.Address).toNat = 0 from rfl]
  rw [br20] at step20
  cases eq : blocks8 (flags m a) with
  | zero =>
    rw [ite_eq_left (eq)] at step20
    let s27 := s20.setPC (s20.pc+(28))
    have H27 : Ready e a 27 s27 := H20.jump (28) (by decide)
    rw [loopLog]
    have rest : Runs e m a s27 (resetLog e m a) := by
      apply reset he ha hit _ H27 (by rw [eq];exact pref)
      · simp (config := {decide := true}) only [s20, s19, s18, s17, s16, getNext, getPutSame, getPutOther, getPc, getPS, s27, k15, k14, cu] <;> rfl
      · simp (config := {decide := true}) only [s20, s19, s18, s17, s16, getNext, getPutSame, getPutOther, getPc, getPS, s27, k15, k14, nv] <;> rfl
    obtain ⟨f,walk,post⟩ := rest
    exact ⟨f,step13 _ _ (step14 _ _ (step15 _ _ (step16 _ _ (step17 _ _ (step18 _ _ (step19 _ _ (step20 _ _ (walk)))))))),post⟩
  | succ n =>
    rw [ite_eq_right (show ¬blocks8 (flags m a) = 0 by omega)] at step20
    let s21 := s20.advancePC
    have H21 : Ready e a 21 s21 := H20.follow
    have rest : Runs e m a s21 (loopLog e m a 0 (n+1)) := by
      apply copyLoop he ha hit n 0 (by rw [eq,Nat.zero_add]) _ H21 pref
      · simp (config := {decide := true}) only [s21, s20, s19, s18, s17, s16, getNext, getPutSame, getPutOther, getPc, getPS, k15, k14, pr, Nat.add_zero] <;> rfl
      · simp (config := {decide := true}) only [s21, s20, s19, s18, s17, s16, getNext, getPutSame, getPutOther, getPc, getPS, k15, k14, cu, Nat.add_zero] <;> rfl
      · simp only [s21,getNext,cn,eq]
      · simp (config := {decide := true}) only [s21, s20, s19, s18, s17, s16, getNext, getPutSame, getPutOther, getPc, getPS, k15, k14, cu, Nat.add_zero] <;> rfl
      · simp (config := {decide := true}) only [s21, s20, s19, s18, s17, s16, getNext, getPutSame, getPutOther, getPc, getPS, k15, k14, nv, Nat.add_zero] <;> rfl
    obtain ⟨f,walk,post⟩ := rest
    exact ⟨f,step13 _ _ (step14 _ _ (step15 _ _ (step16 _ _ (step17 _ _ (step18 _ _ (step19 _ _ (step20 _ _ (walk)))))))),post⟩

private theorem subNat {x y : Nat} (h : y ≤ x) : addr x - addr y = addr (x-y) := by
  have eq : addr (x-y) + addr y = addr x := by rw [← BitVec.ofNat_add,Nat.sub_add_cancel h]
  exact (congrArg (fun v => v - addr y) eq.symm).trans (BitVec.add_sub_cancel ..)

theorem execution (e : Env) (m : Lantern.Reference.Memory) (a : Args)
    (he : Entry m a) (ha : admitted e m a) :
    Runs e m a e.state (footprint e m a) := by
  let s0 := e.state
  have H0 : Ready e a 0 s0 :=
    ⟨by simpa [s0,pcAt,ha.1.offset] using ha.2.pc,ha.2.running,
      ⟨ha.2.loaded,fun _ => rfl,fun _ h => h⟩,rfl,rfl,
      ha.2.argRegs 0 (by simp [argsList,EpochReset.argsList]),ha.2.argRegs 3 (by simp [argsList,EpochReset.argsList]),fun _ _ _ => rfl⟩
  have mem : s0.mem.read8 = m := funext ha.2.memory
  have h1 := he.order
  have h2 : currOff m a ≤ nextOff m a := by have := he.used;omega
  unfold footprint
  let s1 := (put s0 4 (addr (a.state+head a.preset/4096*4096))).advancePC
  obtain ⟨step0,H1⟩ := logicalStep ha (s := s0) H0 4 (addr (a.state+head a.preset/4096*4096))
    (by decide) (by decide) (high 4 (head a.preset)) rfl (by
      have eq : ∀ p, e.prog.evalInst (high 4 (head p)) s0 =
          (put s0 4 (get s0 0 + addr (head p/4096*4096))).advancePC := by
        intro p; cases p <;> simp [Program.evalInst,execInstWithSvc,evalAddSub,State.writeReg,
          State.readReg,addWithCarry64_false_res] <;> rfl
      rw [eq,H0.right,← BitVec.ofNat_add])
    (Event.mk.injEq .. |>.mpr ⟨H0.pc,H0.sp,rfl,rfl⟩) rfl rfl
  obtain ⟨step1,H2⟩ := readStep ha (s := s1) H1 5 4 (head a.preset%4096) (a.state+head a.preset)
    (by decide) (by decide) rfl (by
      have v : get s1 4 = addr (a.state+head a.preset/4096*4096) := by simp (config := {decide := true}) only [s1, getNext, getPutSame, getPutOther, getPc, getPS] <;> rfl
      rw [v,← BitVec.ofNat_add];congr 1;omega)
    (fun _ hj => (fixedInside he (by omega) : Inside a (a.state+head a.preset) 8).atByte he hj)
  have val1 : u64At s1.mem.read8 (a.state+head a.preset) = prevOff m a := by change u64At s0.mem.read8 _ = _;rw [mem];rfl
  rw [val1] at step1 H2
  let s2 := (put s1 5 (addr (prevOff m a))).advancePC
  obtain ⟨step2,H3⟩ := readStep ha (s := s2) H2 6 4 (head a.preset%4096+16) (a.state+head a.preset+16)
    (by decide) (by decide) rfl (by
      have v : get s2 4 = addr (a.state+head a.preset/4096*4096) := by simp (config := {decide := true}) only [s2, s1, getNext, getPutSame, getPutOther, getPc, getPS] <;> rfl
      rw [v,← BitVec.ofNat_add];congr 1;omega)
    (fun _ hj => (fixedInside he (by omega) : Inside a (a.state+head a.preset+16) 8).atByte he hj)
  have val2 : u64At s2.mem.read8 (a.state+head a.preset+16) = currOff m a := by change u64At s0.mem.read8 _ = _;rw [mem];rfl
  rw [val2] at step2 H3
  let s3 := (put s2 6 (addr (currOff m a))).advancePC
  obtain ⟨step3,H4⟩ := readStep ha (s := s3) H3 7 4 (head a.preset%4096+24) (a.state+head a.preset+24)
    (by decide) (by decide) rfl (by
      have v : get s3 4 = addr (a.state+head a.preset/4096*4096) := by simp (config := {decide := true}) only [s3, s2, s1, getNext, getPutSame, getPutOther, getPc, getPS] <;> rfl
      rw [v,← BitVec.ofNat_add];congr 1;omega)
    (fun _ hj => (fixedInside he (by omega) : Inside a (a.state+head a.preset+24) 8).atByte he hj)
  have val3 : u64At s3.mem.read8 (a.state+head a.preset+24) = flags m a := by change u64At s0.mem.read8 _ = _;rw [mem];rfl
  rw [val3] at step3 H4
  let s4 := (put s3 7 (addr (flags m a))).advancePC
  let s5 := (put s4 8 (addr (currOff m a - prevOff m a))).advancePC
  obtain ⟨step4,H5⟩ := logicalStep ha (s := s4) H4 8 (addr (currOff m a - prevOff m a))
    (by decide) (by decide) (regOp .SUB (r 8) (r 6) (r 5)) rfl (by
      rw [subRegStep]; simp (config := {decide := true}) only [s4, s3, s2, s1, getNext, getPutSame, getPutOther, getPc, getPS, subNat h1] <;> rfl)
    (Event.mk.injEq .. |>.mpr ⟨H4.pc,H4.sp,rfl,rfl⟩) rfl rfl
  let s6 := (s5.setPState (AddWithCarry64 (addr (currOff m a - prevOff m a)) (~~~(addr (flags m a))) true).2).advancePC
  have step5 : Fragment e s5 s6 (quiet e 5) :=
    one (s := s5) (i := ⟨5,by decide⟩) ha.1 H5.mem.loaded H5.running H5.pc
      rfl rfl (by
        change e.prog.evalInst (regOp .SUBS .xzr (r 8) (r 7)) s5 = _
        rw [cmpStep]
        simp (config := {decide := true}) only [s5, s4, s3, s2, s1, getNext, getPutSame, getPutOther, getPc, getPS, s6] <;> rfl)
      (Event.mk.injEq .. |>.mpr ⟨H5.pc,H5.sp,rfl,rfl⟩)
  have H6 : Ready e a 6 s6 := H5.flags _
  have ub4 : currOff m a - prevOff m a < 2^64 := by have : currOff m a < 2^64 := u64At_lt ..;omega
  have step6 : Fragment e s6 (e.prog.evalInst (.bCond .CC 124) s6) (quiet e 6) :=
    one (s := s6) (i := ⟨6,by decide⟩) ha.1 H6.mem.loaded H6.running H6.pc
      rfl rfl rfl (Event.mk.injEq .. |>.mpr ⟨H6.pc,H6.sp,rfl,rfl⟩)
  have br6 : e.prog.evalInst (.bCond .CC 124) s6 =
      if currOff m a - prevOff m a < flags m a then s6.setPC (s6.pc+124) else s6.advancePC := by
    change (if ConditionHolds .CC (AddWithCarry64 (addr (currOff m a - prevOff m a)) (~~~(addr (flags m a))) true).2 then s6.setPC (s6.pc+124) else s6.advancePC) = _
    simp only [condCC,decide_eq_true_eq,BitVec.lt_def,BitVec.toNat_ofNat,
      Nat.mod_eq_of_lt ub4,Nat.mod_eq_of_lt (show flags m a < 2^64 from u64At_lt ..)]
  rw [br6] at step6
  by_cases b4 : currOff m a - prevOff m a < flags m a
  · rw [ite_eq_left b4]
    rw [ite_eq_left (b4)] at step6
    let s37 := s6.setPC (s6.pc+(124))
    have H37 : Ready e a 37 s37 := H6.jump (124) (by decide)
    have ok : Post m a 1 s37.mem.read8 := by
      change Post m a 1 s0.mem.read8
      rw [mem];exact postError (by unfold sufficient;omega)
    obtain ⟨f,walk,post⟩ := finish1 ha _ H37 ok
    exact ⟨f,step0 _ _ (step1 _ _ (step2 _ _ (step3 _ _ (step4 _ _ (step5 _ _ (step6 _ _ (walk))))))),post⟩
  rw [ite_eq_right b4]
  rw [ite_eq_right (b4)] at step6
  let s7 := s6.advancePC
  have H7 : Ready e a 7 s7 := H6.follow
  unfold roomLog
  let s8 := (put s7 9 (addr (a.state+validators a.preset/4096*4096))).advancePC
  obtain ⟨step7,H8⟩ := logicalStep ha (s := s7) H7 9 (addr (a.state+validators a.preset/4096*4096))
    (by decide) (by decide) (high 9 (validators a.preset)) rfl (by
      have eq : ∀ p, e.prog.evalInst (high 9 (validators p)) s7 =
          (put s7 9 (get s7 0 + addr (validators p/4096*4096))).advancePC := by
        intro p; cases p <;> simp [Program.evalInst,execInstWithSvc,evalAddSub,State.writeReg,
          State.readReg,addWithCarry64_false_res] <;> rfl
      rw [eq,H7.right,← BitVec.ofNat_add])
    (Event.mk.injEq .. |>.mpr ⟨H7.pc,H7.sp,rfl,rfl⟩) rfl rfl
  obtain ⟨step8,H9⟩ := readStep ha (s := s8) H8 9 9 (validators a.preset%4096) (a.state+validators a.preset)
    (by decide) (by decide) rfl (by
      have v : get s8 9 = addr (a.state+validators a.preset/4096*4096) := by simp (config := {decide := true}) only [s8, s7, s6, s5, s4, s3, s2, s1, getNext, getPutSame, getPutOther, getPc, getPS] <;> rfl
      rw [v,← BitVec.ofNat_add];congr 1;omega)
    (fun _ hj => (validatorInside he : Inside a (a.state+validators a.preset) 8).atByte he hj)
  have val8 : u64At s8.mem.read8 (a.state+validators a.preset) = size m a := by change u64At s0.mem.read8 _ = _;rw [mem];rfl
  rw [val8] at step8 H9
  let s9 := (put s8 9 (addr (size m a))).advancePC
  obtain ⟨step9,H10⟩ := readStep ha (s := s9) H9 8 4 (head a.preset%4096+160) (a.state+head a.preset+160)
    (by decide) (by decide) rfl (by
      have v : get s9 4 = addr (a.state+head a.preset/4096*4096) := by simp (config := {decide := true}) only [s9, s8, s7, s6, s5, s4, s3, s2, s1, getNext, getPutSame, getPutOther, getPc, getPS] <;> rfl
      rw [v,← BitVec.ofNat_add];congr 1;omega)
    (fun _ hj => (fixedInside he (by omega) : Inside a (a.state+head a.preset+160) 8).atByte he hj)
  have val9 : u64At s9.mem.read8 (a.state+head a.preset+160) = nextOff m a := by change u64At s0.mem.read8 _ = _;rw [mem];rfl
  rw [val9] at step9 H10
  let s10 := (put s9 8 (addr (nextOff m a))).advancePC
  let s11 := (put s10 8 (addr (nextOff m a - currOff m a))).advancePC
  obtain ⟨step10,H11⟩ := logicalStep ha (s := s10) H10 8 (addr (nextOff m a - currOff m a))
    (by decide) (by decide) (regOp .SUB (r 8) (r 8) (r 6)) rfl (by
      rw [subRegStep]; simp (config := {decide := true}) only [s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, getNext, getPutSame, getPutOther, getPc, getPS, subNat h2] <;> rfl)
    (Event.mk.injEq .. |>.mpr ⟨H10.pc,H10.sp,rfl,rfl⟩) rfl rfl
  let s12 := (s11.setPState (AddWithCarry64 (addr (nextOff m a - currOff m a)) (~~~(addr (size m a))) true).2).advancePC
  have step11 : Fragment e s11 s12 (quiet e 11) :=
    one (s := s11) (i := ⟨11,by decide⟩) ha.1 H11.mem.loaded H11.running H11.pc
      rfl rfl (by
        change e.prog.evalInst (regOp .SUBS .xzr (r 8) (r 9)) s11 = _
        rw [cmpStep]
        simp (config := {decide := true}) only [s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, getNext, getPutSame, getPutOther, getPc, getPS, s12] <;> rfl)
      (Event.mk.injEq .. |>.mpr ⟨H11.pc,H11.sp,rfl,rfl⟩)
  have H12 : Ready e a 12 s12 := H11.flags _
  have ub10 : nextOff m a - currOff m a < 2^64 := by have : nextOff m a < 2^64 := u64At_lt ..;omega
  have step12 : Fragment e s12 (e.prog.evalInst (.bCond .CC 100) s12) (quiet e 12) :=
    one (s := s12) (i := ⟨12,by decide⟩) ha.1 H12.mem.loaded H12.running H12.pc
      rfl rfl rfl (Event.mk.injEq .. |>.mpr ⟨H12.pc,H12.sp,rfl,rfl⟩)
  have br12 : e.prog.evalInst (.bCond .CC 100) s12 =
      if nextOff m a - currOff m a < size m a then s12.setPC (s12.pc+100) else s12.advancePC := by
    change (if ConditionHolds .CC (AddWithCarry64 (addr (nextOff m a - currOff m a)) (~~~(addr (size m a))) true).2 then s12.setPC (s12.pc+100) else s12.advancePC) = _
    simp only [condCC,decide_eq_true_eq,BitVec.lt_def,BitVec.toNat_ofNat,
      Nat.mod_eq_of_lt ub10,Nat.mod_eq_of_lt (show size m a < 2^64 from u64At_lt ..)]
  rw [br12] at step12
  by_cases b10 : nextOff m a - currOff m a < size m a
  · rw [ite_eq_left b10]
    rw [ite_eq_left (b10)] at step12
    let s37 := s12.setPC (s12.pc+(100))
    have H37 : Ready e a 37 s37 := H12.jump (100) (by decide)
    have ok : Post m a 1 s37.mem.read8 := by
      change Post m a 1 s0.mem.read8
      rw [mem];exact postError (by unfold sufficient;omega)
    obtain ⟨f,walk,post⟩ := finish1 ha _ H37 ok
    exact ⟨f,step0 _ _ (step1 _ _ (step2 _ _ (step3 _ _ (step4 _ _ (step5 _ _ (step6 _ _ (step7 _ _ (step8 _ _ (step9 _ _ (step10 _ _ (step11 _ _ (step12 _ _ (walk))))))))))))),post⟩
  rw [ite_eq_right b10]
  rw [ite_eq_right (b10)] at step12
  let s13 := s12.advancePC
  have H13 : Ready e a 13 s13 := H12.follow
  have hit : sufficient m a := by unfold sufficient;omega
  have rest : Runs e m a s13 (copyLog e m a) := by
    apply copy he ha hit s13 H13 mem
    · simp (config := {decide := true}) only [s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, getNext, getPutSame, getPutOther, getPc, getPS] <;> rfl
    · simp (config := {decide := true}) only [s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, getNext, getPutSame, getPutOther, getPc, getPS] <;> rfl
    · simp (config := {decide := true}) only [s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, getNext, getPutSame, getPutOther, getPc, getPS] <;> rfl
    · simp (config := {decide := true}) only [s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, getNext, getPutSame, getPutOther, getPc, getPS] <;> rfl
    · simp (config := {decide := true}) only [s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, getNext, getPutSame, getPutOther, getPc, getPS] <;> rfl
  obtain ⟨f,walk,post⟩ := rest
  exact ⟨f,step0 _ _ (step1 _ _ (step2 _ _ (step3 _ _ (step4 _ _ (step5 _ _ (step6 _ _ (step7 _ _ (step8 _ _ (step9 _ _ (step10 _ _ (step11 _ _ (step12 _ _ (walk))))))))))))),post⟩
structure Safe (e : Env) (a : Args) (l : List Event) (fuel : Nat) : Prop where
  sp : ∀ ev ∈ l, ev.low = e.state.sp
  silent : calls e l = []
  accesses : ∀ x ∈ l.flatMap Event.accesses,
    (∃ p, (p = a.out ∨ Inside a p 8) ∧ x = ⟨true,addr p,8⟩) ∨
      (∃ p, Inside a p 8 ∧ x = ⟨false,addr p,8⟩)
  steps : l.length ≤ fuel

private theorem Safe.add {e : Env} {a : Args} {l : List Event} {fuel : Nat}
    (h : Safe e a l fuel) (i : Nat) (xs : List DataAccess)
    (ok : ∀ x ∈ xs, (∃ p, (p = a.out ∨ Inside a p 8) ∧ x = ⟨true,addr p,8⟩) ∨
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
    (h : Safe e a l fuel) (i : Nat) {p : Nat} (ok : p = a.out ∨ Inside a p 8) :
    Safe e a (writeLog e i p :: l) (fuel+1) :=
  h.add i _ (fun _ hx => Or.inl ⟨p,ok,List.mem_singleton.mp hx⟩)


private theorem Safe.read {e : Env} {a : Args} {l : List Event} {fuel : Nat}
    (h : Safe e a l fuel) (i : Nat) {p : Nat} (ok : Inside a p 8) :
    Safe e a (readLog e i p :: l) (fuel+1) :=
  h.add i _ (fun _ hx => Or.inr ⟨p,ok,List.mem_singleton.mp hx⟩)
private theorem Safe.raise {e : Env} {a : Args} {l : List Event} {u v : Nat}
    (h : Safe e a l u) (le : u ≤ v) : Safe e a l v :=
  ⟨h.sp,h.silent,h.accesses,Nat.le_trans h.steps le⟩



private theorem clearSafe {e : Env} {a : Args} {m : Lantern.Reference.Memory}
    (hit : Bounds m a) (j n : Nat) (lim : j+8*n = 8*blocks8 (size m a)) :
    Safe e a (clearLog e m a j n) (3+4*n) := by
  induction n generalizing j with
  | zero =>
    have nil : Safe e a [] 0 := ⟨by simp,rfl,by simp,by simp⟩
    exact (((nil.skip 36).skip 35).out 34 (.inl rfl))
  | succ n ih =>
    rw [clearLog]
    have h30 : Inside a (curr m a+j) 8 := currInside hit (.inr (by omega))
    have r := ih (j+8) (by omega)
    exact (((((r.skip 33).skip 32).skip 31).out 30 (.inr h30))).raise (by omega)

private theorem loopSafe {e : Env} {a : Args} {m : Lantern.Reference.Memory}
    (hit : Bounds m a) (j n : Nat) (lim : j+8*n = 8*blocks8 (flags m a)) :
    Safe e a (loopLog e m a j n) (6+4*blocks8 (size m a)+6*n) := by
  induction n generalizing j with
  | zero =>
    have r := clearSafe (e := e) hit 0 (blocks8 (size m a)) (by omega)
    exact ((((r.skip 29).skip 28).skip 27)).raise (by omega)
  | succ n ih =>
    rw [loopLog]
    have h21 : Inside a (curr m a+j) 8 := currInside hit (.inl (by omega))
    have h22 : Inside a (prev m a+j) 8 := prevInside hit (by omega)
    have r := ih (j+8) (by omega)
    exact (((((((r.skip 26).skip 25).skip 24).skip 23).out 22 (.inr h22)).read 21 h21)).raise (by omega)

theorem safety (e : Env) (m : Lantern.Reference.Memory) (a : Args) (he : Entry m a) :
    Safe e a (footprint e m a) (stepBound m a) := by
  have nil : Safe e a [] 0 := ⟨by simp,rfl,by simp,by simp⟩
  have miss : Safe e a (missLog e) 2 := ((nil.skip 38).skip 37)
  have h1 : Inside a (a.state+head a.preset) 8 := fixedInside he (by omega)
  have h2 : Inside a (a.state+head a.preset+16) 8 := fixedInside he (by omega)
  have h3 : Inside a (a.state+head a.preset+24) 8 := fixedInside he (by omega)
  have h8 : Inside a (a.state+validators a.preset) 8 := validatorInside he
  have h9 : Inside a (a.state+head a.preset+160) 8 := fixedInside he (by omega)
  have h13 : Inside a (prevCount a) 8 := fixedInside he (by simp only [prevCount,currCount] <;> omega)
  have h14 : Inside a (currCount a) 8 := fixedInside he (by simp only [prevCount,currCount] <;> omega)
  have first : Safe e a (if currOff m a - prevOff m a < flags m a then missLog e else roomLog e m a)
      (21+6*blocks8 (flags m a)+4*blocks8 (size m a)) := by
    split
    · exact miss.raise (by omega)
    · next pr =>
      have t : Safe e a (if nextOff m a - currOff m a < size m a then missLog e else copyLog e m a)
          (15+6*blocks8 (flags m a)+4*blocks8 (size m a)) := by
        split
        · exact miss.raise (by omega)
        · next cu =>
          have hit := bounds he (show sufficient m a by unfold sufficient;omega)
          have r := loopSafe (e := e) hit 0 (blocks8 (flags m a)) (by omega)
          exact (((((((((r.skip 20).skip 19).skip 18).skip 17).skip 16).skip 15).out 14 (.inr h14)).out 13 (.inr h13))).raise (by omega)
      exact (((((((t.skip 12).skip 11).skip 10).read 9 h9).read 8 h8).skip 7)).raise (by omega)
  exact ((((((((first.skip 6).skip 5).skip 4).read 3 h3).read 2 h2).read 1 h1).skip 0)).raise (by unfold stepBound;omega)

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
    · exact Or.inr (hd.atByte he (List.mem_range.mp hj))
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
  obtain ⟨p,c,t,r,n⟩ := sameHeader he (fun q h => hm q h (fun x => x))
  have clear (j i : Nat) : clearLog e₁ m₁ a j i = clearLog e₂ m₂ a j i := by
    induction i generalizing j with
    | zero => simp only [clearLog,endLog,quiet,writeLog,pcAt,hp.1,hp.2.2.2.2.2.1]
    | succ i ih => simp only [clearLog,ih,quiet,writeLog,curr,c,pcAt,hp.1,hp.2.2.2.2.2.1]
  have loop (j i : Nat) : loopLog e₁ m₁ a j i = loopLog e₂ m₂ a j i := by
    induction i generalizing j with
    | zero => simp only [loopLog,resetLog,clear,n,quiet,pcAt,hp.1,hp.2.2.2.2.2.1]
    | succ i ih => simp only [loopLog,ih,quiet,readLog,writeLog,prev,curr,p,c,pcAt,hp.1,hp.2.2.2.2.2.1]
  simp only [footprint,roomLog,copyLog,missLog,loop,p,c,t,r,n,readLog,writeLog,quiet,pcAt,hp.1,hp.2.2.2.2.2.1] <;> rfl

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

abbrev ControlTrace := Lantern.Reference.ParticipationFlagUpdates.ControlTrace machine controlExecution

theorem controlTrace : ControlTrace := by
  intro e₁ e₂ m₁ m₂ a f₁ f₂ pcs₁ pcs₂ he₁ he₂ ha₁ ha₂ hp hm ex₁ ex₂
  obtain ⟨_, hw₁, _⟩ := execution e₁ m₁ a he₁ ha₁
  obtain ⟨_, hw₂, _⟩ := execution e₂ m₂ a he₂ ha₂
  obtain ⟨t₁, hx₁, rfl⟩ := ex₁
  obtain ⟨t₂, hx₂, rfl⟩ := ex₂
  rw [(DWalk.unique hx₁ hw₁).2, (DWalk.unique hx₂ hw₂).2]
  exact congrArg (List.map Event.pc) (sameLog he₁ hp hm)

private def sampleArgs : Args := ⟨.minimal,0x2000038,0x2010000,0x2020000,0x2100000,0x4000,1928,8⟩
private def sampleBase : Lantern.Reference.Address := 0x37b040
private def sampleProg : Program := .ofWords sampleBase (words .minimal).toList
private def sampleData (p : Lantern.Reference.Address) : BitVec 8 :=
  if p.toNat = 0x2001b81 || p.toNat = 0x2001b91 || p.toNat = 0x2001c21 then 32 else 0
private def sampleMem : Arm64.Memory := {
  cells := fun p => if sampleBase.toNat ≤ p.toNat ∧ p.toNat < sampleBase.toNat + 156 then
    some (some Perm.rx, (sampleProg).code[(p - sampleBase).toNat]!)
    else some (some Perm.rw, sampleData p)
}
private def sampleEnv : Env := {
  state := {
    pc := sampleBase
    sp := 0x3000000
    regs := (((RegFile.empty.write 0 (addr sampleArgs.state)).write 1 (addr sampleArgs.config)).write 2 (addr sampleArgs.scratch)).write 3 (addr sampleArgs.out)
    mem := (sampleMem)
    status := .Running
  }
  prog := (sampleProg)
  base := sampleBase
  textBytes := 156
  calleeName := fun _ => ""
  mkEvent := event
  stackBytes := 0
  entryOffset := 0
}

private theorem sampleLoaded : (sampleProg).CodeLoaded (sampleMem) := by
  unfold Program.CodeLoaded
  refine ⟨by decide, by decide, ?_⟩
  intro i hi
  change i < 156 at hi
  have hp : (sampleBase + addr i).toNat = 0x37b040 + i := by
    rw [BitVec.toNat_add, BitVec.toNat_ofNat, show sampleBase.toNat = 0x37b040 from rfl,
      Nat.mod_eq_of_lt (by omega : i < 2 ^ 64), Nat.mod_eq_of_lt (by omega)]
  have hi' : (sampleBase + addr i - sampleBase).toNat = i := by
    rw [show sampleBase + addr i - sampleBase = addr i by bv_omega]
    rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]
  have hc : (sampleMem).cells (sampleBase + addr i) = some (some Perm.rx, (sampleProg).code[i]) := by
    simp only [sampleMem, hp, show sampleBase.toNat = 0x37b040 from rfl, hi']
    rw [ite_eq_left (by omega : 0x37b040 ≤ 0x37b040 + i ∧ 0x37b040 + i < 0x37b040 + 156),
      getElem!_pos (sampleProg).code i hi]
  change (sampleMem).read8 (sampleBase + addr i) = _ ∧ (sampleMem).perm (sampleBase + addr i) = some Perm.rx ∧
    (sampleMem).isLazyFree (sampleBase + addr i) = false
  simp [Arm64.Memory.read8, Arm64.Memory.perm, Arm64.Memory.isLazyFree, hc] <;> exact ⟨rfl, rfl⟩

private theorem samplePerm (q : Lantern.Reference.Address) (hq : 0x37b040 + 156 ≤ q.toNat) :
    (sampleMem).canRead q 1 = true ∧ (sampleMem).canWrite q 1 = true := by
  have hc : (sampleMem).cells q = some (some Perm.rw, sampleData q) := by
    change (if 0x37b040 ≤ q.toNat ∧ q.toNat < 0x37b040 + 156 then _ else _) = _
    rw [ite_eq_right (by omega : ¬(0x37b040 ≤ q.toNat ∧ q.toNat < 0x37b040 + 156))]
  simp only [Arm64.Memory.canRead, Arm64.Memory.canWrite, Arm64.Memory.allPerm, Arm64.Memory.allNoLazyFree,
    Arm64.Memory.perm, Arm64.Memory.isLazyFree, hc]
  exact ⟨rfl, rfl⟩

theorem nonVacuity : ∃ e m a, contract.entry m a ∧ (machine).admissible e m a := by
  refine ⟨(sampleEnv), (sampleMem).read8, sampleArgs, ?_, ?_⟩
  · change Entry (sampleMem).read8 sampleArgs
    constructor
    · constructor <;> (try simp only [Fits,Apart]) <;> decide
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
      change (0x2100000 ≤ q.toNat ∧ q.toNat < 0x2100000 + 8) ∨ (0x2000038 ≤ q.toNat ∧ q.toNat < 0x2000038 + 0x4000) at hq
      change 0x37b040 ≤ q.toNat ∧ q.toNat < 0x37b040 + 156 at h
      omega
    · intro q hq
      change 0x3000000 - 0 ≤ q.toNat ∧ q.toNat < 0x3000000 at hq
      omega
    · intro q hq
      change 0x2000038 ≤ q.toNat ∧ q.toNat < 0x2000038 + 0x4000 at hq
      exact ((samplePerm) q (by omega)).1
    · intro q hq
      change (0x2100000 ≤ q.toNat ∧ q.toNat < 0x2100000 + 8) ∨ (0x2000038 ≤ q.toNat ∧ q.toNat < 0x2000038 + 0x4000) at hq
      exact (samplePerm) q (by omega)


end Lantern.Proofs.ARM64.lantern_process_participation_flag_updates

namespace Lantern.ARM64.lantern_process_participation_flag_updates

abbrev machine := Lantern.Proofs.ARM64.lantern_process_participation_flag_updates.machine
abbrev stepBound := Lantern.Proofs.ARM64.lantern_process_participation_flag_updates.stepBound

theorem equal : Lantern.Reference.ParticipationFlagUpdates.spec.Equal .arm64 stepBound machine :=
  Lantern.Proofs.ARM64.lantern_process_participation_flag_updates.equal

theorem publicTrace : Lantern.Reference.ParticipationFlagUpdates.spec.PublicTrace machine :=
  Lantern.Proofs.ARM64.lantern_process_participation_flag_updates.publicTrace

theorem nonVacuity : ∃ e m a, Lantern.Reference.ParticipationFlagUpdates.spec.entry m a ∧ machine.admissible e m a :=
  Lantern.Proofs.ARM64.lantern_process_participation_flag_updates.nonVacuity

theorem controlTrace : Lantern.Proofs.ARM64.lantern_process_participation_flag_updates.ControlTrace :=
  Lantern.Proofs.ARM64.lantern_process_participation_flag_updates.controlTrace

end Lantern.ARM64.lantern_process_participation_flag_updates
