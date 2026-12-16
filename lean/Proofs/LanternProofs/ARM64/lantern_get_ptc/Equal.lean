import LanternProofs.ARM64.lantern_seen_size.TailOps
import LanternProofs.ARM64.lantern_store_size.Execution
import LanternReference.GetMaxPayloadGasLimit
import LanternProofs.GetPtc
import LanternModels.ARM64.lantern_get_ptcImage
import LanternProofs.ARM64.lantern_app_store_slot.Loop

namespace Lantern.Proofs.ARM64.lantern_get_ptc

open Arm64 Lantern.Contract Lantern.Models Lantern.Models.ARM64
open Lantern.Reference Lantern.Reference.GetPtc
open Lantern.Proofs.ARM64.Contract Lantern.Proofs.ARM64.Helpers Lantern.Proofs.ARM64.Helpers.Mem
open Lantern.Proofs.ARM64.lantern_app_store_slot
  (r get put load movZ regOp retInst event loadStep movZStep immOp subResult cmpStep subC subZ addRegStep subRegStep retStep
    getPutSame getPutOther getNext getPc pcAt advancePcAt pcForward)

set_option linter.unusedSimpArgs false
set_option maxHeartbeats 2400000
set_option maxRecDepth 6144

private abbrev contract := spec


abbrev stepBound (_m : Lantern.Reference.Memory) (_a : Args) := 1560

def words (p : Preset) := match p with
  | .mainnet => lantern_get_ptc.words0
  | .minimal => lantern_get_ptc.words1

private abbrev field (dst base : Nat) (off : BitVec 64) : Instr :=
  .ldr .W64 .X64 false (r dst) (.Offset (r base) off)

private abbrev publish (src : Nat) (off : BitVec 64) : Instr := .str .X64 (r src) (.Offset (r 3) off)

private abbrev high (p : Preset) : Instr :=
  .moveWide .W64 .MOVK (r 5) (BitVec.ofNat 16 (start p / 65536)) 16
private abbrev rightShift (dst src n : Nat) : Instr := .bitfield .W64 .UBFM (r dst) (r src) n 63
private abbrev leftShift (n : Nat) : Instr := .bitfield .W64 .UBFM (r 7) (r 7) (64-n) (63-n)
private abbrev mask (p : Preset) : Instr :=
  .logicalImm .W64 .AND (r 4) (r 4) (addr (slotsPerEpoch p - 1))
private abbrev checkThree : Instr := .addSubImm .W64 .SUBS .xzr (r 7) 3 false

def instrs (p : Preset) : Array Instr :=
  #[field 4 1 0,field 5 0 48,field 6 2 112,
    rightShift 7 4 (log2SlotsPerEpoch p),rightShift 5 5 (log2SlotsPerEpoch p),regOp .SUBS .xzr (r 7) (r 6),
    .bCond .CC 112,immOp .ADD 7 7 1,regOp .SUB (r 7) (r 7) (r 5),
    checkThree,.bCond .CS 96,leftShift (log2SlotsPerEpoch p),
    mask p,regOp .ADD (r 7) (r 7) (r 4),leftShift (shift p),
    movZ 5 (BitVec.ofNat 16 (start p)),high p,regOp .ADD (r 5) (r 0) (r 5),
    regOp .ADD (r 5) (r 5) (r 7),movZ 6 (BitVec.ofNat 16 (rounds p)),field 7 5 0,
    field 8 5 8,field 9 5 16,field 10 5 24,
    publish 7 0,publish 8 8,publish 9 16,
    publish 10 24,immOp .ADD 5 5 32,immOp .ADD 3 3 32,
    immOp .SUB 6 6 1,.cbz .W64 true (r 6) (-44),movZ 0 0,
    retInst,movZ 0 71,retInst]

theorem decoded (p : Preset) (i : Fin 36) : decode (words p)[i.val]! = some (instrs p)[i.val]! := by
  cases p <;> decide +revert

def program (e : Env) (p : Preset) : Program := .ofWords e.base (words p).toList

structure Image (e : Env) (p : Preset) : Prop where
  offset : e.entryOffset = 0
  size : e.textBytes = 144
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
    (placed : e.prog.CodeLoaded s.mem) {i : Fin 36} (pc : s.pc = pcAt e i.val) :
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
  have hsize : e.prog.code.length = 144 := by
    rw [h.prog, program, ofWords_code_length]
    cases p <;> decide
  have hbase : e.prog.base = e.base := by rw [h.prog, program]; rfl
  have hout : ¬Within out 8 (e.prog.base + addr i) := fun hw => by
    apply apart _ hw
    rw [hbase, hsize] at hfit
    have hi' : i < 144 := hsize ▸ hi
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

private theorem one {e : Env} {s t : State} {ev : Event} {i : Fin 36}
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


private structure Stable (e : Env) (a : Args) (b : Arm64.Memory) : Prop where
  loaded : e.prog.CodeLoaded b
  perm : ∀ q, b.perm q = e.state.mem.perm q
  lazyOk : ∀ q, e.state.mem.isLazyFree q = false → b.isLazyFree q = false
  same : ∀ q, Readable a q → b.read8 q = e.state.mem.read8 q

private theorem uintRead {e : Env} {m : Lantern.Reference.Memory} {a : Args}
    (ha : admitted e m a) {b : Arm64.Memory} (h : Stable e a b) (p : Nat)
    (permit : ∀ j : Nat, j < 8 → Readable a (addr p + addr j)) :
    b.read64 (addr p) = addr (u64At m p) := by
  apply BitVec.eq_of_toNat_eq
  rw [read64_toNat_eq_u64At b b.read8 (fun _ => rfl), BitVec.toNat_ofNat,
    Nat.mod_eq_of_lt (u64At_lt m p)]
  apply AllZero.readLE_agree
  intro j hj
  rw [h.same _ (by simpa only [← BitVec.ofNat_add] using permit j hj),ha.2.memory]

private structure Ready (e : Env) (a : Args) (i : Nat) (s : State) : Prop where
  pc : s.pc = pcAt e i
  running : s.status = .Running
  mem : Stable e a s.mem
  sp : s.sp = e.state.sp
  fp : floatingState s = floatingState e.state
  right : get s 0 = addr a.state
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
    (dst base off p : Nat) (small : dst < 18 ∧ dst ≠ 0)
    (hi : i < 36) (op : (instrs a.preset)[i]! = field dst base (addr off))
    (loc : get s base + addr off = addr p)
    (permit : ∀ j : Nat, j < 8 → Readable a (addr p + addr j)) :
    let b := (put s dst (addr (u64At m p))).advancePC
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
    · rw [loadField _ _ _ _ _ perm,loc,uintRead ha h.mem _ permit]
    · exact Event.mk.injEq .. |>.mpr ⟨h.pc,h.sp,congrArg (fun p => [DataAccess.mk false p 8]) loc,rfl⟩
  · refine ⟨advancePcAt (s := put s dst _) h.pc,h.running,h.mem,h.sp,h.fp,?_,?_⟩
    · simp only [b,getNext,getPutOther _ _ _ _ (show 0#5 ≠ BitVec.ofNat 5 dst by
        intro eq;have h := congrArg BitVec.toNat eq;simp only [BitVec.toNat_ofNat] at h;omega),h.right]
    · intro j lo up
      simp only [b,getNext,getPutOther _ _ _ _ (apartReg lo up (show dst < 18 by omega)),h.saved j lo up]

private theorem logicalStep {e : Env} {m : Lantern.Reference.Memory} {a : Args}
    (ha : admitted e m a) {s : State} {i : Nat} (h : Ready e a i s)
    (dst : Nat) (v : BitVec 64) (small : dst < 18 ∧ dst ≠ 0)
    (hi : i < 36) (op : Instr) (hw : (instrs a.preset)[i]! = op)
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
  · refine ⟨advancePcAt (s := put s dst _) h.pc,h.running,h.mem,h.sp,h.fp,?_,?_⟩
    · simp only [b,getNext,getPutOther _ _ _ _ (show 0#5 ≠ BitVec.ofNat 5 dst by
        intro eq;have h := congrArg BitVec.toNat eq;simp only [BitVec.toNat_ofNat] at h;omega),h.right]
    · intro j lo up
      simp only [b,getNext,getPutOther _ _ _ _ (apartReg lo up (show dst < 18 by omega)),h.saved j lo up]



private theorem Ready.jump {e : Env} {a : Args} {i j : Nat} {s : State}
    (h : Ready e a i s) (off : BitVec 64) (hoff : addr (4*i) + off = addr (4*j)) :
    Ready e a j (s.setPC (s.pc + off)) :=
  ⟨pcForward h.pc off hoff,h.running,h.mem,h.sp,h.fp,h.right,h.saved⟩

private theorem Ready.follow {e : Env} {a : Args} {i : Nat} {s : State}
    (h : Ready e a i s) : Ready e a (i+1) s.advancePC :=
  ⟨advancePcAt h.pc,h.running,h.mem,h.sp,h.fp,h.right,h.saved⟩

private theorem Ready.flags {e : Env} {a : Args} {i : Nat} {s : State} (h : Ready e a i s)
    (p : PState) : Ready e a (i+1) (s.setPState p).advancePC :=
  ⟨advancePcAt (s := s.setPState p) h.pc,h.running,h.mem,h.sp,h.fp,h.right,h.saved⟩


private theorem condLS (x y : BitVec 64) :
    ConditionHolds .LS (AddWithCarry64 x (~~~y) true).2 = decide (x.toNat ≤ y.toNat) := by
  simp only [ConditionHolds, subC, subZ]
  apply Bool.eq_iff_iff.mpr
  simp only [Bool.or_eq_true,Bool.not_eq_true',Bool.and_eq_false_iff, Bool.not_eq_false',
    decide_eq_false_iff_not,decide_eq_true_eq, beq_iff_eq]
  bv_omega


private theorem storeStep (p : Program) (s : State) (src : Nat) (off : BitVec 64)
    (hc : s.mem.canWrite (get s 3 + off) 8 = true) :
    p.evalInst (publish src off) s =
      (s.setMem (s.mem.write64 (get s 3 + off) (get s src))).advancePC := by
  change s.mem.canWrite (s.readReg64 (.gpr 3#5) + off) 8 = true at hc
  simp [Program.evalInst, publish, execInstWithSvc, execStr, checkAddrSPAligned, checkRegSPAligned,
    evalAddrMode, AddrMode.baseReg, MemWidth.bytes, Memory.writeSized, argReg, hc]
  rfl

private theorem emit {e : Env} {a : Args} {m : Lantern.Reference.Memory} (ha : admitted e m a)
    {b : State} (loaded : e.prog.CodeLoaded b.mem) (run : b.status = .Running) (sp : b.sp = e.state.sp)
    (k src off p n : Nat) (small : k < 36) (pc : b.pc = pcAt e k)
    (op : (instrs a.preset)[k]! = publish src (addr off)) (ptr : get b 3 + addr off = addr p)
    (value : get b src = addr n) (bound : n < 2^64) (hf : Fits p 8)
    (perm : ∀ q, Writable a q → b.mem.canWrite q 1 = true)
    (allow : ∀ q, Within p 8 q → Writable a q) :
    let c := (b.setMem (b.mem.write64 (addr p) (addr n))).advancePC
    Fragment e b c (writeLog e k p) ∧ e.prog.CodeLoaded c.mem ∧ Write b.mem.read8 p n c.mem.read8 := by
  intro c
  have store : e.prog.evalInst (publish src (addr off)) b = c := by
    have hc : b.mem.canWrite (get b 3 + addr off) 8 = true := by
      rw [ptr]
      exact canWrite8_of_canWrite1 _ _ (fun _ hj => perm _
        (allow _ (addr_within_sub hf (by decide : 0 + 8 ≤ 8) hj)))
    rw [storeStep _ _ _ _ hc,ptr,value]
  refine ⟨?_,codeAfterStore ha.1 hf _ (fun q h => ha.2.dataApart q (allow q h)) loaded,?_,?_⟩
  · apply one (i := ⟨k,small⟩) ha.1 loaded run pc
    all_goals simp only [op]
    · rfl
    · rfl
    · exact store
    · exact Event.mk.injEq .. |>.mpr ⟨pc,sp,congrArg (fun p => [DataAccess.mk true p 8]) ptr,rfl⟩
  · exact ⟨bound,(readLE_write64 b.mem p (addr n) hf).trans (Nat.mod_eq_of_lt bound)⟩
  · exact read8_write64_outside _ _ hf _


private theorem finish0 {e : Env} {a : Args} {m : Lantern.Reference.Memory}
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
  have fetched := fetch (s := d) (i := ⟨33,by decide⟩) ha.1 loaded pd
  change _ = some retInst at fetched
  have done := DWalk.last (s := d) (prog := e.prog) (mkEv := e.mkEvent) h.running
    fetched (by rfl) (by rw [last]; exact h.running)
  have obs : e.mkEvent retInst d = quiet e 33 := by
    rw [ha.1.mkEvent]
    exact Event.mk.injEq .. |>.mpr ⟨pd,h.sp,rfl,rfl⟩
  rw [last,obs] at done

  have third : Fragment e b d (quiet e 32) :=
    one (s := b) (i := ⟨32,by decide⟩) ha.1 loaded h.running pc rfl rfl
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
    (ha : admitted e m a) (b : State) (h : Ready e a 34 b)
    (ok : Post m a 71 b.mem.read8) : Runs e m a b [quiet e 34, quiet e 35] := by
  have pc := h.pc
  have loaded : e.prog.CodeLoaded b.mem := h.mem.loaded
  let d := (put b 0 71).advancePC
  let f := d.setPC (ret e)
  have pd : d.pc = pcAt e 35 := advancePcAt (s := put b 0 71) pc
  have saved (k : Nat) (lo : 18 ≤ k) (up : k ≤ 30) : get d k = get e.state k := by
    have same : get b k = get b k := rfl
    simp only [d,getNext,getPutOther _ _ _ _ (apartReg lo up (by decide : 0 < 18)),same]
    exact h.saved k lo up
  have last : e.prog.evalInst retInst d = f := by
    rw [retStep,saved 30 (by decide) (by decide)]
    rfl
  have fetched := fetch (s := d) (i := ⟨35,by decide⟩) ha.1 loaded pd
  change _ = some retInst at fetched
  have done := DWalk.last (s := d) (prog := e.prog) (mkEv := e.mkEvent) h.running
    fetched (by rfl) (by rw [last]; exact h.running)
  have obs : e.mkEvent retInst d = quiet e 35 := by
    rw [ha.1.mkEvent]
    exact Event.mk.injEq .. |>.mpr ⟨pd,h.sp,rfl,rfl⟩
  rw [last,obs] at done

  have third : Fragment e b d (quiet e 34) :=
    one (s := b) (i := ⟨34,by decide⟩) ha.1 loaded h.running pc rfl rfl
      (movZStep e.prog b 0 71) (Event.mk.injEq .. |>.mpr ⟨pc,h.sp,rfl,rfl⟩)
  refine ⟨f,third _ _ done,⟨⟨⟨rfl,h.sp,?_,?_⟩,h.fp⟩,h.running,?_,?_⟩,?_⟩
  · intro j lo up
    exact saved j (by omega) (by omega)
  · exact saved 18 (by decide) (by decide)
  · exact h.mem.perm
  · exact h.mem.lazyOk
  · simp only [f,d,getPc,getNext,getPutSame _ 0 _ (by decide)]
    exact ok


private theorem writeStep {e : Env} {a : Args} {m : Lantern.Reference.Memory} (ha : admitted e m a)
    (he : Entry m a) {b : State} {k : Nat} (h : Ready e a k b)
    (reg off j : Nat) (small : k < 36) (op : (instrs a.preset)[k]! = publish reg (addr off))
    (ptr : get b 3 + addr off = addr (dst a j))
    (value : get b reg = addr (item m a j)) (hj : j < count a.preset) :
    ∃ c, Fragment e b c (writeLog e k (dst a j)) ∧ Ready e a (k+1) c ∧
    Write b.mem.read8 (dst a j) (item m a j) c.mem.read8 ∧ (∀ r, get c r = get b r) := by
  let c := (b.setMem (b.mem.write64 (addr (dst a j)) (addr (item m a j)))).advancePC
  have pm : ∀ q, Writable a q → b.mem.canWrite q 1 = true := by
    intro q hq
    simpa only [Arm64.Memory.canWrite,Arm64.Memory.allPerm,h.mem.perm] using (ha.2.writePerm _ hq).2
  obtain ⟨frag,ld,w⟩ := emit ha h.mem.loaded h.running h.sp k reg off _ _ small h.pc op ptr
    value (u64At_lt ..) (dstFits he hj) pm (dstWithin hj)
  refine ⟨c,frag,⟨advancePcAt (s := b.setMem _) h.pc,h.running,
    ⟨ld,?_,?_,?_⟩,h.sp,h.fp,h.right,h.saved⟩,w,fun _ => rfl⟩
  · intro q
    exact (perm_write64 ..).trans (h.mem.perm q)
  · intro q l
    exact isLazyFree_write64_false _ _ _ _ (h.mem.lazyOk q l)
  · intro q r
    refine (w.frame q ?_).trans (h.mem.same q r)
    intro hw
    have ho := dstWithin hj q hw
    have a1 := he.apartState
    have a2 := he.apartSlot
    have a3 := he.apartConfig
    unfold Readable Writable Within Apart at *
    omega

private theorem addrNext (p i j : Nat) :
    addr (p+8*i) + addr (8*j) = addr (p+8*(i+j)) := by
  rw [← BitVec.ofNat_add,Nat.mul_add,Nat.add_assoc]

private theorem incStep (p : Program) (s : State) (k : Nat) (hk : k = 5 ∨ k = 3) :
    p.evalInst (immOp .ADD k k 32) s = (put s k (get s k + 32)).advancePC := by
  rcases hk with rfl|rfl <;>
    change (put _ _ (AddWithCarry64 _ 32 false).1).advancePC = _ <;> rw [addWithCarry64_false_res] <;> rfl

private theorem decStep (p : Program) (s : State) :
    p.evalInst (immOp .SUB 6 6 1) s = (put s 6 (get s 6 - 1)).advancePC := by
  change (put s 6 (AddWithCarry64 (get s 6) (~~~1) true).1).advancePC = _
  rw [subResult]

def loopLog (e : Env) (m : Lantern.Reference.Memory) (a : Args) (j : Nat) : Nat → List Event
  | 0 => [quiet e 32,quiet e 33]
  | n+1 => readLog e 20 (src m a (j+0)) :: readLog e 21 (src m a (j+1)) :: readLog e 22 (src m a (j+2)) :: readLog e 23 (src m a (j+3)) ::
    writeLog e 24 (dst a (j+0)) :: writeLog e 25 (dst a (j+1)) :: writeLog e 26 (dst a (j+2)) :: writeLog e 27 (dst a (j+3)) ::
    quiet e 28 :: quiet e 29 :: quiet e 30 :: quiet e 31 ::
    loopLog e m a (j+4) n

def missLog (e : Env) := [quiet e 34,quiet e 35]

def copyLog (e : Env) (m : Lantern.Reference.Memory) (a : Args) :=
  quiet e 11 ::
    quiet e 12 :: quiet e 13 :: quiet e 14 :: quiet e 15 ::
    quiet e 16 :: quiet e 17 :: quiet e 18 :: quiet e 19 ::
    loopLog e m a 0 (rounds a.preset)

def deltaLog (e : Env) (m : Lantern.Reference.Memory) (a : Args) :=
  quiet e 7 ::
    quiet e 8 :: quiet e 9 :: quiet e 10 :: if 3 ≤ (delta m a).toNat then missLog e else copyLog e m a

def footprint (e : Env) (m : Lantern.Reference.Memory) (a : Args) :=
  readLog e 0 (a.slot) :: readLog e 1 (a.state+48) :: readLog e 2 (a.config+112) :: quiet e 3 ::
    quiet e 4 :: quiet e 5 :: quiet e 6 :: if epoch m a < forkEpoch m a then missLog e else deltaLog e m a

private theorem predecessor (n : Nat) : addr (n+1) - 1 = addr n := by
  unfold addr
  rw [BitVec.ofNat_add]
  exact BitVec.add_sub_cancel ..

private theorem nz {n : Nat} (h : n < 2^64) : addr n ≠ 0 ↔ n ≠ 0 := by
  rw [Ne,← BitVec.toNat_inj,BitVec.toNat_ofNat,Nat.mod_eq_of_lt h,show (0 : Lantern.Reference.Address).toNat = 0 from rfl]

private theorem iterate {e : Env} {m : Lantern.Reference.Memory} {a : Args}
    (he : Entry m a) (ha : admitted e m a) (hit : available m a)
    (n j : Nat) (lim : j + 4*(n+1) = count a.preset)
    (s20 : State) (H20 : Ready e a 20 s20)
    (pref : Prefix m a j s20.mem.read8) (ptr : get s20 5 = addr (src m a j))
    (out : get s20 3 = addr (dst a j)) (cnt : get s20 6 = addr (n+1)) :
    Runs e m a s20 (loopLog e m a j (n+1)) := by
  induction n using Nat.strongRecOn generalizing j s20 with
  | ind n ih =>
  rw [loopLog]
  have b0 : j+0 < count a.preset := by omega
  have fit0 : Fits (src m a (j+0)) 8 := by
    have bd := srcBounds hit
    have f := he.stateFits
    simp only [src,Fits,width] at bd f ⊢
    omega
  obtain ⟨step20,H21⟩ := readStep ha (s := s20) H20 7 5 0 (src m a (j+0))
    (by decide) (by decide) rfl (by
      have t : get s20 5 = addr (src m a j) := ptr
      rw [t];exact addrNext (source m a) j 0)
    (fun _ hj => srcWithin hit b0 _ (addr_within_sub (base := src m a (j+0)) (off := 0) (len := 8) fit0 (by decide : 0+8 ≤ 8) hj))
  let s21 := (put s20 7 (addr (item m a (j+0)))).advancePC
  have b1 : j+1 < count a.preset := by omega
  have fit1 : Fits (src m a (j+1)) 8 := by
    have bd := srcBounds hit
    have f := he.stateFits
    simp only [src,Fits,width] at bd f ⊢
    omega
  obtain ⟨step21,H22⟩ := readStep ha (s := s21) H21 8 5 8 (src m a (j+1))
    (by decide) (by decide) rfl (by
      have t : get s21 5 = addr (src m a j) := by simp (config := {decide := true}) only [s21, getNext, getPutSame, getPutOther, getPc, getPS, ptr] <;> rfl
      rw [t];exact addrNext (source m a) j 1)
    (fun _ hj => srcWithin hit b1 _ (addr_within_sub (base := src m a (j+1)) (off := 0) (len := 8) fit1 (by decide : 0+8 ≤ 8) hj))
  let s22 := (put s21 8 (addr (item m a (j+1)))).advancePC
  have b2 : j+2 < count a.preset := by omega
  have fit2 : Fits (src m a (j+2)) 8 := by
    have bd := srcBounds hit
    have f := he.stateFits
    simp only [src,Fits,width] at bd f ⊢
    omega
  obtain ⟨step22,H23⟩ := readStep ha (s := s22) H22 9 5 16 (src m a (j+2))
    (by decide) (by decide) rfl (by
      have t : get s22 5 = addr (src m a j) := by simp (config := {decide := true}) only [s22, s21, getNext, getPutSame, getPutOther, getPc, getPS, ptr] <;> rfl
      rw [t];exact addrNext (source m a) j 2)
    (fun _ hj => srcWithin hit b2 _ (addr_within_sub (base := src m a (j+2)) (off := 0) (len := 8) fit2 (by decide : 0+8 ≤ 8) hj))
  let s23 := (put s22 9 (addr (item m a (j+2)))).advancePC
  have b3 : j+3 < count a.preset := by omega
  have fit3 : Fits (src m a (j+3)) 8 := by
    have bd := srcBounds hit
    have f := he.stateFits
    simp only [src,Fits,width] at bd f ⊢
    omega
  obtain ⟨step23,H24⟩ := readStep ha (s := s23) H23 10 5 24 (src m a (j+3))
    (by decide) (by decide) rfl (by
      have t : get s23 5 = addr (src m a j) := by simp (config := {decide := true}) only [s23, s22, s21, getNext, getPutSame, getPutOther, getPc, getPS, ptr] <;> rfl
      rw [t];exact addrNext (source m a) j 3)
    (fun _ hj => srcWithin hit b3 _ (addr_within_sub (base := src m a (j+3)) (off := 0) (len := 8) fit3 (by decide : 0+8 ≤ 8) hj))
  let s24 := (put s23 10 (addr (item m a (j+3)))).advancePC
  have pref24 : Prefix m a j s24.mem.read8 := pref
  have out24 : get s24 3 = addr (dst a j) := by simp (config := {decide := true}) only [s24, s23, s22, s21, getNext, getPutSame, getPutOther, getPc, getPS, out] <;> rfl
  have v24 : get s24 7 = addr (item m a (j+0)) := by simp (config := {decide := true}) only [s24, s23, s22, s21, getNext, getPutSame, getPutOther, getPc, getPS] <;> rfl
  obtain ⟨s25,step24,H25,w24,keep25⟩ := writeStep ha he (b := s24) H24 7 0 (j+0)
    (by decide) rfl (by rw [out24];exact addrNext a.out j 0) v24 b0
  have pref25 : Prefix m a (j+1) s25.mem.read8 := pref24.push he b0 w24
  have out25 : get s25 3 = addr (dst a j) := by simp (config := {decide := true}) only [s24, s23, s22, s21, getNext, getPutSame, getPutOther, getPc, getPS, out, keep25] <;> rfl
  have v25 : get s25 8 = addr (item m a (j+1)) := by
    simp (config := {decide := true}) only [s24, s23, s22, s21, getNext, getPutSame, getPutOther, getPc, getPS, keep25] <;> rfl
  obtain ⟨s26,step25,H26,w25,keep26⟩ := writeStep ha he (b := s25) H25 8 8 (j+1)
    (by decide) rfl (by rw [out25];exact addrNext a.out j 1) v25 b1
  have pref26 : Prefix m a (j+2) s26.mem.read8 := pref25.push he b1 w25
  have out26 : get s26 3 = addr (dst a j) := by simp (config := {decide := true}) only [s24, s23, s22, s21, getNext, getPutSame, getPutOther, getPc, getPS, out, keep25, keep26] <;> rfl
  have v26 : get s26 9 = addr (item m a (j+2)) := by
    simp (config := {decide := true}) only [s24, s23, s22, s21, getNext, getPutSame, getPutOther, getPc, getPS, keep25, keep26] <;> rfl
  obtain ⟨s27,step26,H27,w26,keep27⟩ := writeStep ha he (b := s26) H26 9 16 (j+2)
    (by decide) rfl (by rw [out26];exact addrNext a.out j 2) v26 b2
  have pref27 : Prefix m a (j+3) s27.mem.read8 := pref26.push he b2 w26
  have out27 : get s27 3 = addr (dst a j) := by simp (config := {decide := true}) only [s24, s23, s22, s21, getNext, getPutSame, getPutOther, getPc, getPS, out, keep25, keep26, keep27] <;> rfl
  have v27 : get s27 10 = addr (item m a (j+3)) := by
    simp (config := {decide := true}) only [s24, s23, s22, s21, getNext, getPutSame, getPutOther, getPc, getPS, keep25, keep26, keep27] <;> rfl
  obtain ⟨s28,step27,H28,w27,keep28⟩ := writeStep ha he (b := s27) H27 10 24 (j+3)
    (by decide) rfl (by rw [out27];exact addrNext a.out j 3) v27 b3
  have pref28 : Prefix m a (j+4) s28.mem.read8 := pref27.push he b3 w27
  have p28 : get s28 5 = addr (src m a j) := by simp (config := {decide := true}) only [s24, s23, s22, s21, getNext, getPutSame, getPutOther, getPc, getPS, keep28, keep27, keep26, keep25, ptr] <;> rfl
  have o28 : get s28 3 = addr (dst a j) := by rw [keep28,out27]
  have n28 : get s28 6 = addr (n+1) := by simp (config := {decide := true}) only [s24, s23, s22, s21, getNext, getPutSame, getPutOther, getPc, getPS, keep28, keep27, keep26, keep25, cnt] <;> rfl
  let s29 := (put s28 5 (addr (src m a (j+4)))).advancePC
  obtain ⟨step28,H29⟩ := logicalStep ha (s := s28) H28 5 (addr (src m a (j+4)))
    (by decide) (by decide) (immOp .ADD 5 5 32) rfl (by
      rw [incStep _ _ _ (by decide)]
      have h : get s28 5 = addr (src m a j) := p28
      rw [h,show addr (src m a j) + 32 = addr (src m a (j+4)) from addrNext (source m a) j 4])
    (Event.mk.injEq .. |>.mpr ⟨H28.pc,H28.sp,rfl,rfl⟩) rfl rfl
  let s30 := (put s29 3 (addr (dst a (j+4)))).advancePC
  obtain ⟨step29,H30⟩ := logicalStep ha (s := s29) H29 3 (addr (dst a (j+4)))
    (by decide) (by decide) (immOp .ADD 3 3 32) rfl (by
      rw [incStep _ _ _ (by decide)]
      have h : get s29 3 = addr (dst a j) := o28
      rw [h,show addr (dst a j) + 32 = addr (dst a (j+4)) from addrNext a.out j 4])
    (Event.mk.injEq .. |>.mpr ⟨H29.pc,H29.sp,rfl,rfl⟩) rfl rfl
  let s31 := (put s30 6 (addr n)).advancePC
  obtain ⟨step30,H31⟩ := logicalStep ha (s := s30) H30 6 (addr n)
    (by decide) (by decide) (immOp .SUB 6 6 1) rfl (by
      rw [decStep]; simp (config := {decide := true}) only [s30, s29, getNext, getPutSame, getPutOther, getPc, getPS, n28, predecessor] <;> rfl)
    (Event.mk.injEq .. |>.mpr ⟨H30.pc,H30.sp,rfl,rfl⟩) rfl rfl
  have cn : get s31 6 = addr n := by simp (config := {decide := true}) only [s31, getNext, getPutSame, getPutOther, getPc, getPS] <;> rfl
  have step31 : Fragment e s31
      (if addr n ≠ 0 then s31.setPC (s31.pc+(-44)) else s31.advancePC) (quiet e 31) :=
    one (s := s31) (i := ⟨31,by decide⟩) ha.1 H31.mem.loaded H31.running H31.pc
      rfl rfl (by
        change (if !(get s31 6 == 0) then s31.setPC (s31.pc+(-44)) else s31.advancePC) = _
        simp only [cn, Bool.not_eq_true', beq_eq_false_iff_ne] <;> rfl)
      (Event.mk.injEq .. |>.mpr ⟨H31.pc,H31.sp,rfl,rfl⟩)
  have rest : Runs e m a (if addr n ≠ 0 then s31.setPC (s31.pc+(-44)) else s31.advancePC)
      (loopLog e m a (j+4) n) := by
    cases n with
    | zero =>
      rw [ite_eq_right (by decide),loopLog]
      apply finish0 ha _ H31.follow
      apply postHit hit
      rw [← lim]
      exact pref28
    | succ k =>
      have ub := roundsBound a.preset
      rw [countEq] at lim
      rw [ite_eq_left ((nz (by omega)).mpr (by omega))]
      apply ih k (by omega) (j+4) (by rw [countEq]; omega) _ (H31.jump (-44) (by decide)) pref28
      · simp (config := {decide := true}) only [s31, s30, s29, getNext, getPutSame, getPutOther, getPc, getPS, p28] <;> rfl
      · simp (config := {decide := true}) only [s31, s30, s29, getNext, getPutSame, getPutOther, getPc, getPS, o28] <;> rfl
      · simp (config := {decide := true}) only [s31, s30, s29, getNext, getPutSame, getPutOther, getPc, getPS, cn] <;> rfl
  obtain ⟨f,walk,post⟩ := rest
  exact ⟨f,step20 _ _ (step21 _ _ (step22 _ _ (step23 _ _ (step24 _ _ (step25 _ _ (step26 _ _ (step27 _ _ (step28 _ _ (step29 _ _ (step30 _ _ (step31 _ _ (walk)))))))))))),post⟩

private theorem copy {e : Env} {m : Lantern.Reference.Memory} {a : Args}
    (he : Entry m a) (ha : admitted e m a) (hit : available m a)
    (s11 : State) (H11 : Ready e a 11 s11) (mem : s11.mem.read8 = m)
    (out : get s11 3 = addr a.out) (req : get s11 4 = addr (requested m a))
    (diff : get s11 7 = delta m a) : Runs e m a s11 (copyLog e m a) := by
  unfold copyLog
  let s12 := (put s11 7 (delta m a <<< log2SlotsPerEpoch a.preset)).advancePC
  obtain ⟨step11,H12⟩ := logicalStep ha (s := s11) H11 7 (delta m a <<< log2SlotsPerEpoch a.preset)
    (by decide) (by decide) (leftShift (log2SlotsPerEpoch a.preset)) rfl (by
      have step : ∀ p, e.prog.evalInst (leftShift (log2SlotsPerEpoch p)) s11 =
          (put s11 7 (get s11 7 <<< log2SlotsPerEpoch p)).advancePC := by intro p; cases p <;> rfl
      rw [step,diff])
    (Event.mk.injEq .. |>.mpr ⟨H11.pc,H11.sp,rfl,rfl⟩) rfl rfl
  let s13 := (put s12 4 (addr (requested m a) &&& addr (slotsPerEpoch a.preset - 1))).advancePC
  obtain ⟨step12,H13⟩ := logicalStep ha (s := s12) H12 4 (addr (requested m a) &&& addr (slotsPerEpoch a.preset - 1))
    (by decide) (by decide) (mask a.preset) rfl (by
      change (put s12 4 (get s12 4 &&& addr (slotsPerEpoch a.preset - 1))).advancePC = _
      simp (config := {decide := true}) only [s12, getNext, getPutSame, getPutOther, getPc, getPS, req] <;> rfl)
    (Event.mk.injEq .. |>.mpr ⟨H12.pc,H12.sp,rfl,rfl⟩) rfl rfl
  let s14 := (put s13 7 (addr (index m a))).advancePC
  obtain ⟨step13,H14⟩ := logicalStep ha (s := s13) H13 7 (addr (index m a))
    (by decide) (by decide) (regOp .ADD (r 7) (r 7) (r 4)) rfl (by
      rw [addRegStep]; simp (config := {decide := true}) only [s13, s12, getNext, getPutSame, getPutOther, getPc, getPS, offsetEq hit] <;> rfl)
    (Event.mk.injEq .. |>.mpr ⟨H13.pc,H13.sp,rfl,rfl⟩) rfl rfl
  let s15 := (put s14 7 (addr (index m a * width a.preset))).advancePC
  obtain ⟨step14,H15⟩ := logicalStep ha (s := s14) H14 7 (addr (index m a * width a.preset))
    (by decide) (by decide) (leftShift (shift a.preset)) rfl (by
      have step : ∀ p, e.prog.evalInst (leftShift (GetPtc.shift p)) s14 =
          (put s14 7 (get s14 7 <<< GetPtc.shift p)).advancePC := by intro p; cases p <;> rfl
      rw [step]; simp (config := {decide := true}) only [s14, getNext, getPutSame, getPutOther, getPc, getPS, scaleEq] <;> rfl)
    (Event.mk.injEq .. |>.mpr ⟨H14.pc,H14.sp,rfl,rfl⟩) rfl rfl
  let s16 := (put s15 5 ((BitVec.ofNat 16 (start a.preset)).setWidth 64)).advancePC
  obtain ⟨step15,H16⟩ := logicalStep ha (s := s15) H15 5 ((BitVec.ofNat 16 (start a.preset)).setWidth 64)
    (by decide) (by decide) (movZ 5 (BitVec.ofNat 16 (start a.preset))) rfl (by
      exact movZStep ..)
    (Event.mk.injEq .. |>.mpr ⟨H15.pc,H15.sp,rfl,rfl⟩) rfl rfl
  let s17 := (put s16 5 (addr (start a.preset))).advancePC
  obtain ⟨step16,H17⟩ := logicalStep ha (s := s16) H16 5 (addr (start a.preset))
    (by decide) (by decide) (high a.preset) rfl (by
      change (put s16 5 ((get s16 5 &&& ~~~(0xffff#64 <<< 16)) |||
        ((BitVec.ofNat 16 (start a.preset / 65536)).setWidth 64 <<< 16))).advancePC = _
      simp only [s16,getNext,getPutSame _ 5 _ (by decide)]
      cases a.preset <;> rfl)
    (Event.mk.injEq .. |>.mpr ⟨H16.pc,H16.sp,rfl,rfl⟩) rfl rfl
  let s18 := (put s17 5 (addr (a.state+start a.preset))).advancePC
  obtain ⟨step17,H18⟩ := logicalStep ha (s := s17) H17 5 (addr (a.state+start a.preset))
    (by decide) (by decide) (regOp .ADD (r 5) (r 0) (r 5)) rfl (by
      rw [addRegStep,H17.right]; simp (config := {decide := true}) only [s17, getNext, getPutSame, getPutOther, getPc, getPS, ← BitVec.ofNat_add] <;> rfl)
    (Event.mk.injEq .. |>.mpr ⟨H17.pc,H17.sp,rfl,rfl⟩) rfl rfl
  let s19 := (put s18 5 (addr (source m a))).advancePC
  obtain ⟨step18,H19⟩ := logicalStep ha (s := s18) H18 5 (addr (source m a))
    (by decide) (by decide) (regOp .ADD (r 5) (r 5) (r 7)) rfl (by
      rw [addRegStep]; simp (config := {decide := true}) only [s18, s17, s16, s15, getNext, getPutSame, getPutOther, getPc, getPS, ← BitVec.ofNat_add] <;> rfl)
    (Event.mk.injEq .. |>.mpr ⟨H18.pc,H18.sp,rfl,rfl⟩) rfl rfl
  let s20 := (put s19 6 (addr (rounds a.preset))).advancePC
  obtain ⟨step19,H20⟩ := logicalStep ha (s := s19) H19 6 (addr (rounds a.preset))
    (by decide) (by decide) (movZ 6 (BitVec.ofNat 16 (rounds a.preset))) rfl (by
      rw [movZStep];cases a.preset <;> rfl)
    (Event.mk.injEq .. |>.mpr ⟨H19.pc,H19.sp,rfl,rfl⟩) rfl rfl
  have rest : Runs e m a s20 (loopLog e m a 0 (rounds a.preset)) := by
    have hs : s20.mem.read8 = m := mem
    have num : get s20 6 = addr (rounds a.preset) := by simp (config := {decide := true}) only [s20, getNext, getPutSame, getPutOther, getPc, getPS] <;> rfl
    have ub := roundsBound a.preset
    have eq := countEq a.preset
    generalize rounds a.preset = n at ub eq num ⊢
    cases n with
    | zero => omega
    | succ n =>
      apply iterate he ha hit n 0 (by omega) _ H20 _ _ _ num
      · rw [hs];exact empty m a
      · simp (config := {decide := true}) only [s20, s19, getNext, getPutSame, getPutOther, getPc, getPS] <;> rfl
      · simp (config := {decide := true}) only [s20, s19, s18, s17, s16, s15, s14, s13, s12, getNext, getPutSame, getPutOther, getPc, getPS, out] <;> rfl
  obtain ⟨f,walk,post⟩ := rest
  exact ⟨f,step11 _ _ (step12 _ _ (step13 _ _ (step14 _ _ (step15 _ _ (step16 _ _ (step17 _ _ (step18 _ _ (step19 _ _ (walk))))))))),post⟩

private theorem adjust {e : Env} {m : Lantern.Reference.Memory} {a : Args}
    (he : Entry m a) (ha : admitted e m a) (fork : ¬epoch m a < forkEpoch m a)
    (s7 : State) (H7 : Ready e a 7 s7) (mem : s7.mem.read8 = m)
    (out : get s7 3 = addr a.out) (req : get s7 4 = addr (requested m a))
    (cur : get s7 5 = addr (nowEpoch m a)) (ep : get s7 7 = addr (epoch m a)) :
    Runs e m a s7 (deltaLog e m a) := by
  unfold deltaLog
  let s8 := (put s7 7 (addr (epoch m a) + 1)).advancePC
  obtain ⟨step7,H8⟩ := logicalStep ha (s := s7) H7 7 (addr (epoch m a) + 1)
    (by decide) (by decide) (immOp .ADD 7 7 1) rfl (by
      change (put s7 7 (AddWithCarry64 (get s7 7) 1 false).1).advancePC = _
      rw [addWithCarry64_false_res,ep])
    (Event.mk.injEq .. |>.mpr ⟨H7.pc,H7.sp,rfl,rfl⟩) rfl rfl
  let s9 := (put s8 7 (delta m a)).advancePC
  obtain ⟨step8,H9⟩ := logicalStep ha (s := s8) H8 7 (delta m a)
    (by decide) (by decide) (regOp .SUB (r 7) (r 7) (r 5)) rfl (by
      rw [subRegStep]; simp (config := {decide := true}) only [s8, getNext, getPutSame, getPutOther, getPc, getPS, cur, delta] <;> rfl)
    (Event.mk.injEq .. |>.mpr ⟨H8.pc,H8.sp,rfl,rfl⟩) rfl rfl
  let s10 := (s9.setPState (AddWithCarry64 (delta m a) (~~~3) true).2).advancePC
  have step9 : Fragment e s9 s10 (quiet e 9) :=
    one (s := s9) (i := ⟨9,by decide⟩) ha.1 H9.mem.loaded H9.running H9.pc rfl rfl (by
      change (s9.setPState (AddWithCarry64 (get s9 7) (~~~3) true).2).advancePC = _
      simp (config := {decide := true}) only [s9, getNext, getPutSame, getPutOther, getPc, getPS, s10] <;> rfl)
      (Event.mk.injEq .. |>.mpr ⟨H9.pc,H9.sp,rfl,rfl⟩)
  have H10 : Ready e a 10 s10 := H9.flags _
  have step10 : Fragment e s10 (e.prog.evalInst (.bCond .CS 96) s10) (quiet e 10) :=
    one (s := s10) (i := ⟨10,by decide⟩) ha.1 H10.mem.loaded H10.running H10.pc
      rfl rfl rfl (Event.mk.injEq .. |>.mpr ⟨H10.pc,H10.sp,rfl,rfl⟩)
  have br10 : e.prog.evalInst (.bCond .CS 96) s10 =
      if 3 ≤ (delta m a).toNat then s10.setPC (s10.pc+96) else s10.advancePC := by
    change (if ConditionHolds .CS (AddWithCarry64 (delta m a) (~~~3) true).2 then s10.setPC (s10.pc+96) else s10.advancePC) = _
    change (if (AddWithCarry64 (delta m a) (~~~3) true).2.c then _ else _) = _
    rw [subC];simp only [decide_eq_true_eq] <;> rfl
  rw [br10] at step10
  by_cases b : 3 ≤ (delta m a).toNat
  · rw [ite_eq_left b]
    rw [ite_eq_left (b)] at step10
    let s34 := s10.setPC (s10.pc+(96))
    have H34 : Ready e a 34 s34 := H10.jump (96) (by decide)
    have miss : ¬available m a := fun h => Nat.not_lt_of_ge b ((deltaOk m a).mpr h.2)
    have ok : Post m a 71 s34.mem.read8 := by
      change Post m a 71 s7.mem.read8
      rw [mem];exact postError miss
    obtain ⟨f,walk,post⟩ := finish71 ha _ H34 ok
    exact ⟨f,step7 _ _ (step8 _ _ (step9 _ _ (step10 _ _ (walk)))),post⟩
  rw [ite_eq_right b]
  rw [ite_eq_right (b)] at step10
  let s11 := s10.advancePC
  have H11 : Ready e a 11 s11 := H10.follow
  have hit : available m a := ⟨by omega,(deltaOk m a).mp (by omega)⟩
  have rest : Runs e m a s11 (copyLog e m a) := by
    apply copy he ha hit s11 H11 mem
    · simp (config := {decide := true}) only [s11, s10, s9, s8, getNext, getPutSame, getPutOther, getPc, getPS, out] <;> rfl
    · simp (config := {decide := true}) only [s11, s10, s9, s8, getNext, getPutSame, getPutOther, getPc, getPS, req] <;> rfl
    · simp (config := {decide := true}) only [s11, s10, s9, s8, getNext, getPutSame, getPutOther, getPc, getPS, ep] <;> rfl
  obtain ⟨f,walk,post⟩ := rest
  exact ⟨f,step7 _ _ (step8 _ _ (step9 _ _ (step10 _ _ (walk)))),post⟩
theorem execution (e : Env) (m : Lantern.Reference.Memory) (a : Args)
    (he : Entry m a) (ha : admitted e m a) :
    Runs e m a e.state (footprint e m a) := by
  let s0 := e.state
  have H0 : Ready e a 0 s0 :=
    ⟨by simpa [s0,pcAt,ha.1.offset] using ha.2.pc,ha.2.running,
      ⟨ha.2.loaded,fun _ => rfl,fun _ h => h,fun _ _ => rfl⟩,rfl,rfl,
      ha.2.argRegs 0 (by simp [argsList]),fun _ _ _ => rfl⟩
  have slot : get s0 1 = addr a.slot := ha.2.argRegs 1 (by simp [argsList])
  have cfg : get s0 2 = addr a.config := ha.2.argRegs 2 (by simp [argsList])
  have out : get s0 3 = addr a.out := ha.2.argRegs 3 (by simp [argsList])
  have ext : 48+8 ≤ extent a.preset := by cases a.preset <;> decide
  unfold footprint
  obtain ⟨step0,H1⟩ := readStep ha (s := s0) H0 4 1 0 (a.slot)
    (by decide) (by decide) rfl (by rw [slot,BitVec.add_zero]) (fun _ hj => Or.inr (Or.inl (addr_within_sub (base := a.slot) he.slotFits (by decide : 0+8 ≤ 8) hj)))
  let s1 := (put s0 4 (addr (u64At m (a.slot)))).advancePC
  obtain ⟨step1,H2⟩ := readStep ha (s := s1) H1 5 0 48 (a.state+48)
    (by decide) (by decide) rfl (by rw [H1.right,← BitVec.ofNat_add]) (fun _ hj => Or.inl (addr_within_sub he.stateFits ext hj))
  let s2 := (put s1 5 (addr (u64At m (a.state+48)))).advancePC
  obtain ⟨step2,H3⟩ := readStep ha (s := s2) H2 6 2 112 (a.config+112)
    (by decide) (by decide) rfl (by simp (config := {decide := true}) only [s2, s1, getNext, getPutSame, getPutOther, getPc, getPS, cfg, ← BitVec.ofNat_add] <;> rfl) (fun _ hj => Or.inr (Or.inr (addr_within_sub he.configFits (by decide : 112+8 ≤ 120) hj)))
  let s3 := (put s2 6 (addr (u64At m (a.config+112)))).advancePC
  let s4 := (put s3 7 (addr (epoch m a))).advancePC
  obtain ⟨step3,H4⟩ := logicalStep ha (s := s3) H3 7 (addr (epoch m a))
    (by decide) (by decide) (rightShift 7 4 (log2SlotsPerEpoch a.preset)) rfl (by
      have step : ∀ p, e.prog.evalInst (rightShift 7 4 (log2SlotsPerEpoch p)) s3 =
          (put s3 7 (get s3 4 >>> log2SlotsPerEpoch p)).advancePC := by intro p;cases p <;> rfl
      rw [step]; simp (config := {decide := true}) only [s3, s2, s1, getNext, getPutSame, getPutOther, getPc, getPS, quotient a.preset (u64At_lt m (a.slot))] <;> rfl)
    (Event.mk.injEq .. |>.mpr ⟨H3.pc,H3.sp,rfl,rfl⟩) rfl rfl
  let s5 := (put s4 5 (addr (nowEpoch m a))).advancePC
  obtain ⟨step4,H5⟩ := logicalStep ha (s := s4) H4 5 (addr (nowEpoch m a))
    (by decide) (by decide) (rightShift 5 5 (log2SlotsPerEpoch a.preset)) rfl (by
      have step : ∀ p, e.prog.evalInst (rightShift 5 5 (log2SlotsPerEpoch p)) s4 =
          (put s4 5 (get s4 5 >>> log2SlotsPerEpoch p)).advancePC := by intro p;cases p <;> rfl
      rw [step]; simp (config := {decide := true}) only [s4, s3, s2, s1, getNext, getPutSame, getPutOther, getPc, getPS, quotient a.preset (u64At_lt m (a.state+48))] <;> rfl)
    (Event.mk.injEq .. |>.mpr ⟨H4.pc,H4.sp,rfl,rfl⟩) rfl rfl
  let s6 := (s5.setPState (AddWithCarry64 (addr (epoch m a)) (~~~(addr (forkEpoch m a))) true).2).advancePC
  have step5 : Fragment e s5 s6 (quiet e 5) :=
    one (s := s5) (i := ⟨5,by decide⟩) ha.1 H5.mem.loaded H5.running H5.pc
      rfl rfl (by
        change e.prog.evalInst (regOp .SUBS .xzr (r 7) (r 6)) s5 = _
        rw [cmpStep]
        simp (config := {decide := true}) only [s5, s4, s3, s2, s1, getNext, getPutSame, getPutOther, getPc, getPS, s6] <;> rfl)
      (Event.mk.injEq .. |>.mpr ⟨H5.pc,H5.sp,rfl,rfl⟩)
  have H6 : Ready e a 6 s6 := H5.flags _
  have step6 : Fragment e s6 (e.prog.evalInst (.bCond .CC 112) s6) (quiet e 6) :=
    one (s := s6) (i := ⟨6,by decide⟩) ha.1 H6.mem.loaded H6.running H6.pc
      rfl rfl rfl (Event.mk.injEq .. |>.mpr ⟨H6.pc,H6.sp,rfl,rfl⟩)
  have br6 : e.prog.evalInst (.bCond .CC 112) s6 =
      if epoch m a < forkEpoch m a then s6.setPC (s6.pc+112) else s6.advancePC := by
    change (if ConditionHolds .CC (AddWithCarry64 (addr (epoch m a)) (~~~(addr (forkEpoch m a))) true).2 then s6.setPC (s6.pc+112) else s6.advancePC) = _
    simp only [condCC,decide_eq_true_eq,BitVec.lt_def,BitVec.toNat_ofNat,
      Nat.mod_eq_of_lt (epochBound m a),Nat.mod_eq_of_lt (show forkEpoch m a < 2^64 from u64At_lt ..)]
  rw [br6] at step6
  have mem : s0.mem.read8 = m := funext ha.2.memory
  by_cases b : epoch m a < forkEpoch m a
  · rw [ite_eq_left b]
    rw [ite_eq_left (b)] at step6
    let s34 := s6.setPC (s6.pc+(112))
    have H34 : Ready e a 34 s34 := H6.jump (112) (by decide)
    have ok : Post m a 71 s34.mem.read8 := by
      change Post m a 71 s0.mem.read8
      rw [mem];exact postError (fun h => Nat.not_le_of_gt b h.1)
    obtain ⟨f,walk,post⟩ := finish71 ha _ H34 ok
    exact ⟨f,step0 _ _ (step1 _ _ (step2 _ _ (step3 _ _ (step4 _ _ (step5 _ _ (step6 _ _ (walk))))))),post⟩
  rw [ite_eq_right b]
  rw [ite_eq_right (b)] at step6
  let s7 := s6.advancePC
  have H7 : Ready e a 7 s7 := H6.follow
  have rest : Runs e m a s7 (deltaLog e m a) := by
    apply adjust he ha b s7 H7 mem
    · simp (config := {decide := true}) only [s7, s6, s5, s4, s3, s2, s1, getNext, getPutSame, getPutOther, getPc, getPS, out] <;> rfl
    · simp (config := {decide := true}) only [s7, s6, s5, s4, s3, s2, s1, getNext, getPutSame, getPutOther, getPc, getPS, requested] <;> rfl
    · simp (config := {decide := true}) only [s7, s6, s5, s4, s3, s2, s1, getNext, getPutSame, getPutOther, getPc, getPS, nowEpoch] <;> rfl
    · simp (config := {decide := true}) only [s7, s6, s5, s4, s3, s2, s1, getNext, getPutSame, getPutOther, getPc, getPS, epoch] <;> rfl
  obtain ⟨f,walk,post⟩ := rest
  exact ⟨f,step0 _ _ (step1 _ _ (step2 _ _ (step3 _ _ (step4 _ _ (step5 _ _ (step6 _ _ (walk))))))),post⟩
structure Safe (e : Env) (a : Args) (l : List Event) (fuel : Nat) : Prop where
  sp : ∀ ev ∈ l, ev.low = e.state.sp
  silent : calls e l = []
  accesses : ∀ x ∈ l.flatMap Event.accesses,
    (∃ d, d+8 ≤ width a.preset ∧ x = ⟨true,addr (a.out+d),8⟩) ∨
      (∃ p, Inside a p ∧ x = ⟨false,addr p,8⟩)
  steps : l.length ≤ fuel

private theorem Safe.add {e : Env} {a : Args} {l : List Event} {fuel : Nat}
    (h : Safe e a l fuel) (i : Nat) (xs : List DataAccess)
    (ok : ∀ x ∈ xs, (∃ d, d+8 ≤ width a.preset ∧ x = ⟨true,addr (a.out+d),8⟩) ∨
      (∃ p, Inside a p ∧ x = ⟨false,addr p,8⟩)) :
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
    (h : Safe e a l fuel) (i d : Nat) (ok : d+8 ≤ width a.preset) :
    Safe e a (writeLog e i (a.out+d) :: l) (fuel+1) :=
  h.add i _ (fun _ hx => Or.inl ⟨d,ok,List.mem_singleton.mp hx⟩)


private theorem Safe.read {e : Env} {a : Args} {l : List Event} {fuel : Nat}
    (h : Safe e a l fuel) (i : Nat) {p : Nat} (ok : Inside a p) :
    Safe e a (readLog e i p :: l) (fuel+1) :=
  h.add i _ (fun _ hx => Or.inr ⟨p,ok,List.mem_singleton.mp hx⟩)
private theorem Safe.raise {e : Env} {a : Args} {l : List Event} {u v : Nat}
    (h : Safe e a l u) (le : u ≤ v) : Safe e a l v :=
  ⟨h.sp,h.silent,h.accesses,Nat.le_trans h.steps le⟩



private theorem loopSafe {e : Env} {a : Args} {m : Lantern.Reference.Memory}
    (hit : available m a) (j n : Nat) (lim : j+4*n = count a.preset) :
    Safe e a (loopLog e m a j n) (2+12*n) := by
  induction n generalizing j with
  | zero =>
    have nil : Safe e a [] 0 := ⟨by simp,rfl,by simp,by simp⟩
    exact (nil.skip 33).skip 32
  | succ n ih =>
    rw [loopLog]
    have r := ih (j+4) (by omega)
    exact (((((((((((((r.skip 31).skip 30).skip 29).skip 28).out 27 (8*(j+3)) (by unfold width;omega)).out 26 (8*(j+2)) (by unfold width;omega)).out 25 (8*(j+1)) (by unfold width;omega)).out 24 (8*(j+0)) (by unfold width;omega)).read 23 (insideSrc hit (i := j+3) (by omega))).read 22 (insideSrc hit (i := j+2) (by omega))).read 21 (insideSrc hit (i := j+1) (by omega))).read 20 (insideSrc hit (i := j+0) (by omega)))).raise (by omega)

theorem safety (e : Env) (m : Lantern.Reference.Memory) (a : Args) (_he : Entry m a) :
    Safe e a (footprint e m a) (stepBound m a) := by
  have nil : Safe e a [] 0 := ⟨by simp,rfl,by simp,by simp⟩
  have miss : Safe e a (missLog e) 2 := (nil.skip 35).skip 34
  have h0 : Inside a a.slot := Or.inr (Or.inl rfl)
  have h1 : Inside a (a.state+48) := Or.inl (by have := stateSize a.preset;omega)
  have h2 : Inside a (a.config+112) := Or.inr (Or.inr rfl)
  have first : Safe e a (if epoch m a < forkEpoch m a then missLog e else deltaLog e m a) 1551 := by
    split
    · exact miss.raise (by decide)
    · next fork =>
      have t : Safe e a (if 3 ≤ (delta m a).toNat then missLog e else copyLog e m a) 1547 := by
        split
        · exact miss.raise (by decide)
        · next d =>
          have hit : available m a := ⟨by omega,(deltaOk m a).mp (by omega)⟩
          have ub := roundsBound a.preset
          have r := loopSafe (e := e) hit 0 (rounds a.preset) (by rw [countEq,Nat.zero_add])
          exact ((((((((((r.skip 19).skip 18).skip 17).skip 16).skip 15).skip 14).skip 13).skip 12).skip 11)).raise (by omega)
      exact ((((t.skip 10).skip 9).skip 8).skip 7)
  exact ((((((((first.skip 6).skip 5).skip 4).skip 3).read 2 (h2)).read 1 (h1)).read 0 (h0))).raise (by unfold stepBound;decide)
private theorem access {e : Env} {m : Lantern.Reference.Memory} {a : Args} (he : Entry m a)
    {l : List Event} (hs : Safe e a l (stepBound m a))
    (w : Bool) (q : Lantern.Reference.Address) (h : q ∈ dataBytes e w l) :
    if w then contract.writable m a q else contract.readable m a q := by
  obtain ⟨x,hx,hq⟩ := List.mem_flatMap.mp (List.mem_filter.mp h).1
  obtain ⟨hx,hw⟩ := List.mem_filter.mp hx
  rw [← beq_iff_eq.mp hw]
  obtain ⟨j,hj,rfl⟩ := List.mem_map.mp hq
  rcases hs.accesses _ hx with ⟨d,hd,rfl⟩ | ⟨d,hd,rfl⟩
  · exact addr_within_sub he.outFits hd (List.mem_range.mp hj)
  · exact hd.read he (List.mem_range.mp hj)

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
    (he : Entry m₁ a) (hp : SamePublic e₁ e₂)
    (hm : ∀ p, contract.readable m₁ a p → ¬contract.secret m₁ a p → m₁ p = m₂ p) :
    footprint e₁ m₁ a = footprint e₂ m₂ a := by
  obtain ⟨c,r,f⟩ := same he hm
  have eq : ∀ i, src m₁ a i = src m₂ a i := by
    intro i
    simp only [src,source,row,index,nowEpoch,r,c]
  have loop (j n : Nat) : loopLog e₁ m₁ a j n = loopLog e₂ m₂ a j n := by
    induction n generalizing j with
    | zero => simp only [loopLog,quiet,pcAt,hp.1,hp.2.2.2.2.2.1]
    | succ n ih => simp only [loopLog,ih,quiet,readLog,writeLog,eq,pcAt,hp.1,hp.2.2.2.2.2.1]
  simp only [footprint,deltaLog,copyLog,missLog,loop,delta,epoch,nowEpoch,c,r,f,
    readLog,writeLog,quiet,pcAt,hp.1,hp.2.2.2.2.2.1] <;> rfl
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

abbrev ControlTrace := Lantern.Reference.GetPtc.ControlTrace machine controlExecution

theorem controlTrace : ControlTrace := by
  intro e₁ e₂ m₁ m₂ a f₁ f₂ pcs₁ pcs₂ he₁ he₂ ha₁ ha₂ hp hm ex₁ ex₂
  obtain ⟨_, hw₁, _⟩ := execution e₁ m₁ a he₁ ha₁
  obtain ⟨_, hw₂, _⟩ := execution e₂ m₂ a he₂ ha₂
  obtain ⟨t₁, hx₁, rfl⟩ := ex₁
  obtain ⟨t₂, hx₂, rfl⟩ := ex₂
  rw [(DWalk.unique hx₁ hw₁).2, (DWalk.unique hx₂ hw₂).2]
  exact congrArg (List.map Event.pc) (sameLog he₁ hp hm)

private def sampleArgs : Args := ⟨.minimal,0x2000038,0x2010000,0x2020000,0x2100000⟩
private def sampleBase : Lantern.Reference.Address := 0x37b040
private def sampleProg : Program := .ofWords sampleBase (words .minimal).toList
private def sampleData (_p : Lantern.Reference.Address) : BitVec 8 := 0
private def sampleMem : Arm64.Memory := {
  cells := fun p => if sampleBase.toNat ≤ p.toNat ∧ p.toNat < sampleBase.toNat + 144 then
    some (some Perm.rx, (sampleProg).code[(p - sampleBase).toNat]!)
    else some (some Perm.rw, sampleData p)
}
private def sampleEnv : Env := {
  state := {
    pc := sampleBase
    sp := 0x3000000
    regs := (((RegFile.empty.write 0 (addr sampleArgs.state)).write 1 (addr sampleArgs.slot)).write 2 (addr sampleArgs.config)).write 3 (addr sampleArgs.out)
    mem := (sampleMem)
    status := .Running
  }
  prog := (sampleProg)
  base := sampleBase
  textBytes := 144
  calleeName := fun _ => ""
  mkEvent := event
  stackBytes := 0
  entryOffset := 0
}

private theorem sampleLoaded : (sampleProg).CodeLoaded (sampleMem) := by
  unfold Program.CodeLoaded
  refine ⟨by decide, by decide, ?_⟩
  intro i hi
  change i < 144 at hi
  have hp : (sampleBase + addr i).toNat = 0x37b040 + i := by
    rw [BitVec.toNat_add, BitVec.toNat_ofNat, show sampleBase.toNat = 0x37b040 from rfl,
      Nat.mod_eq_of_lt (by omega : i < 2 ^ 64), Nat.mod_eq_of_lt (by omega)]
  have hi' : (sampleBase + addr i - sampleBase).toNat = i := by
    rw [show sampleBase + addr i - sampleBase = addr i by bv_omega]
    rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]
  have hc : (sampleMem).cells (sampleBase + addr i) = some (some Perm.rx, (sampleProg).code[i]) := by
    simp only [sampleMem, hp, show sampleBase.toNat = 0x37b040 from rfl, hi']
    rw [ite_eq_left (by omega : 0x37b040 ≤ 0x37b040 + i ∧ 0x37b040 + i < 0x37b040 + 144),
      getElem!_pos (sampleProg).code i hi]
  change (sampleMem).read8 (sampleBase + addr i) = _ ∧ (sampleMem).perm (sampleBase + addr i) = some Perm.rx ∧
    (sampleMem).isLazyFree (sampleBase + addr i) = false
  simp [Arm64.Memory.read8, Arm64.Memory.perm, Arm64.Memory.isLazyFree, hc] <;> exact ⟨rfl, rfl⟩

private theorem samplePerm (q : Lantern.Reference.Address) (hq : 0x37b040 + 144 ≤ q.toNat) :
    (sampleMem).canRead q 1 = true ∧ (sampleMem).canWrite q 1 = true := by
  have hc : (sampleMem).cells q = some (some Perm.rw, sampleData q) := by
    change (if 0x37b040 ≤ q.toNat ∧ q.toNat < 0x37b040 + 144 then _ else _) = _
    rw [ite_eq_right (by omega : ¬(0x37b040 ≤ q.toNat ∧ q.toNat < 0x37b040 + 144))]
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
      change 0x2100000 ≤ q.toNat ∧ q.toNat < 0x2100000 + 128 at hq
      change 0x37b040 ≤ q.toNat ∧ q.toNat < 0x37b040 + 144 at h
      omega
    · intro q hq
      change 0x3000000 - 0 ≤ q.toNat ∧ q.toNat < 0x3000000 at hq
      omega
    · intro q hq
      change (0x2000038 ≤ q.toNat ∧ q.toNat < 0x2000038 + 0x3948) ∨
        (0x2010000 ≤ q.toNat ∧ q.toNat < 0x2010000 + 8) ∨
        (0x2020000 ≤ q.toNat ∧ q.toNat < 0x2020000 + 120) at hq
      exact ((samplePerm) q (by omega)).1
    · intro q hq
      change 0x2100000 ≤ q.toNat ∧ q.toNat < 0x2100000 + 128 at hq
      exact (samplePerm) q (by omega)


end Lantern.Proofs.ARM64.lantern_get_ptc

namespace Lantern.ARM64.lantern_get_ptc

abbrev machine := Lantern.Proofs.ARM64.lantern_get_ptc.machine
abbrev stepBound := Lantern.Proofs.ARM64.lantern_get_ptc.stepBound

theorem equal : Lantern.Reference.GetPtc.spec.Equal .arm64 stepBound machine :=
  Lantern.Proofs.ARM64.lantern_get_ptc.equal

theorem publicTrace : Lantern.Reference.GetPtc.spec.PublicTrace machine :=
  Lantern.Proofs.ARM64.lantern_get_ptc.publicTrace

theorem nonVacuity : ∃ e m a, Lantern.Reference.GetPtc.spec.entry m a ∧ machine.admissible e m a :=
  Lantern.Proofs.ARM64.lantern_get_ptc.nonVacuity

theorem controlTrace : Lantern.Proofs.ARM64.lantern_get_ptc.ControlTrace :=
  Lantern.Proofs.ARM64.lantern_get_ptc.controlTrace

end Lantern.ARM64.lantern_get_ptc
