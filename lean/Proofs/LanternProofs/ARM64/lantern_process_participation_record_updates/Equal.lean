import LanternProofs.ARM64.lantern_seen_size.TailOps
import LanternProofs.ARM64.lantern_store_size.Execution
import LanternReference.GetMaxPayloadGasLimit
import LanternProofs.ParticipationRecordUpdates
import LanternModels.ARM64.lantern_process_participation_record_updatesImage
import LanternProofs.ARM64.lantern_app_store_slot.Loop

namespace Lantern.Proofs.ARM64.lantern_process_participation_record_updates

open Arm64 Lantern.Contract Lantern.Models Lantern.Models.ARM64
open Lantern.Reference Lantern.Reference.ParticipationRecordUpdates
open Lantern.Proofs.ARM64.Contract Lantern.Proofs.ARM64.Helpers Lantern.Proofs.ARM64.Helpers.Mem
open Lantern.Proofs.ARM64.lantern_app_store_slot
  (r get put load movZ regOp retInst event loadStep movZStep immOp subResult cmpStep subC subZ addRegStep subRegStep retStep
    getPutSame getPutOther getNext getPc pcAt advancePcAt pcForward)

set_option linter.unusedSimpArgs false
set_option maxHeartbeats 550000
set_option maxRecDepth 6144

private abbrev contract := spec


abbrev stepBound (m : Lantern.Reference.Memory) (a : Args) := 23+5*count m a+6*blocks8 (span m a)

def words (p : Preset) := match p with
  | .mainnet => lantern_process_participation_record_updates.words0
  | .minimal => lantern_process_participation_record_updates.words1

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
    regOp .SUB (r 8) (r 6) (r 5),regOp .ADD (r 6) (r 0) (r 6),
    .logicalShift .W64 .ORR (r 11) .xzr (r 6) .LSL 0,.logicalShift .W64 .ORR (r 9) .xzr (r 7) .LSL 0,
    movZ 12 0,.cbz .W64 false (r 9) 24,
    field 10 11 0,regOp .ADD (r 11) (r 11) (r 10),
    regOp .ADD (r 12) (r 12) (r 10),immOp .SUB 9 9 1,
    .cbz .W64 true (r 9) (-16),regOp .SUBS .xzr (r 8) (r 12),
    .bCond .CC 64,publish (r 7) 4 (addr (head p%4096+8)),
    publish .xzr 4 (addr (head p%4096+24)),regOp .ADD (r 5) (r 0) (r 5),
    .bitfield .W64 .UBFM (r 7) (r 12) 3 63,move,
    .cbz .W64 false (r 7) 28,field 10 8 0,
    publish (r 10) 5 0,immOp .ADD 5 5 8,
    immOp .ADD 8 8 8,immOp .SUB 7 7 1,
    .cbz .W64 true (r 7) (-20),publish .xzr 3 0,
    movZ 0 0,retInst,
    movZ 0 1,retInst]

theorem decoded (p : Preset) (i : Fin 34) : decode (words p)[i.val]! = some (instrs p)[i.val]! := by
  cases p <;> decide +revert

def program (e : Env) (p : Preset) : Program := .ofWords e.base (words p).toList

structure Image (e : Env) (p : Preset) : Prop where
  offset : e.entryOffset = 0
  size : e.textBytes = 136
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
    (placed : e.prog.CodeLoaded s.mem) {i : Fin 34} (pc : s.pc = pcAt e i.val) :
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
  have hsize : e.prog.code.length = 136 := by
    rw [h.prog, program, ofWords_code_length]
    cases p <;> decide
  have hbase : e.prog.base = e.base := by rw [h.prog, program]; rfl
  have hout : ¬Within out 8 (e.prog.base + addr i) := fun hw => by
    apply apart _ hw
    rw [hbase, hsize] at hfit
    have hi' : i < 136 := hsize ▸ hi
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

private theorem one {e : Env} {s t : State} {ev : Event} {i : Fin 34}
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
    (hi : i < 34) (op : (instrs a.preset)[i]! = field dst base (addr off))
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
    (hi : i < 34) (op : Instr) (hw : (instrs a.preset)[i]! = op)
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
    (k : Nat) (src : Reg) (base off p n : Nat) (small : k < 34) (pc : b.pc = pcAt e k)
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
    {s : State} {k : Nat} (h : Ready e a k s) (src : Reg) (base off p n : Nat) (small : k < 34)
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
    (ha : admitted e m a) (b : State) (h : Ready e a 30 b)
    (ok : Post m a 0 b.mem.read8) : Runs e m a b [quiet e 30, quiet e 31] := by
  have pc := h.pc
  have loaded : e.prog.CodeLoaded b.mem := h.mem.loaded
  let d := (put b 0 0).advancePC
  let f := d.setPC (ret e)
  have pd : d.pc = pcAt e 31 := advancePcAt (s := put b 0 0) pc
  have saved (k : Nat) (lo : 18 ≤ k) (up : k ≤ 30) : get d k = get e.state k := by
    have same : get b k = get b k := rfl
    simp only [d,getNext,getPutOther _ _ _ _ (apartReg lo up (by decide : 0 < 18)),same]
    exact h.saved k lo up
  have last : e.prog.evalInst retInst d = f := by
    rw [retStep,saved 30 (by decide) (by decide)]
    rfl
  have fetched := fetch (s := d) (i := ⟨31,by decide⟩) ha.1 loaded pd
  change _ = some retInst at fetched
  have done := DWalk.last (s := d) (prog := e.prog) (mkEv := e.mkEvent) h.running
    fetched (by rfl) (by rw [last]; exact h.running)
  have obs : e.mkEvent retInst d = quiet e 31 := by
    rw [ha.1.mkEvent]
    exact Event.mk.injEq .. |>.mpr ⟨pd,h.sp,rfl,rfl⟩
  rw [last,obs] at done

  have third : Fragment e b d (quiet e 30) :=
    one (s := b) (i := ⟨30,by decide⟩) ha.1 loaded h.running pc rfl rfl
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
    (ha : admitted e m a) (b : State) (h : Ready e a 32 b)
    (ok : Post m a 1 b.mem.read8) : Runs e m a b [quiet e 32, quiet e 33] := by
  have pc := h.pc
  have loaded : e.prog.CodeLoaded b.mem := h.mem.loaded
  let d := (put b 0 1).advancePC
  let f := d.setPC (ret e)
  have pd : d.pc = pcAt e 33 := advancePcAt (s := put b 0 1) pc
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
      (movZStep e.prog b 0 1) (Event.mk.injEq .. |>.mpr ⟨pc,h.sp,rfl,rfl⟩)
  refine ⟨f,third _ _ done,⟨⟨⟨rfl,h.sp,?_,?_⟩,h.fp⟩,h.running,?_,?_⟩,?_⟩
  · intro j lo up
    exact saved j (by omega) (by omega)
  · exact saved 18 (by decide) (by decide)
  · exact h.mem.perm
  · exact h.mem.lazyOk
  · simp only [f,d,getPc,getNext,getPutSame _ 0 _ (by decide)]
    exact ok


def endLog (e : Env) (a : Args) := writeLog e 29 (a.out) :: quiet e 30 :: quiet e 31 ::
    []


def loopLog (e : Env) (m : Lantern.Reference.Memory) (a : Args) (j : Nat) : Nat → List Event
  | 0 => endLog e a
  | n+1 => readLog e 23 (curr m a+j) ::
    writeLog e 24 (prev m a+j) :: quiet e 25 :: quiet e 26 :: quiet e 27 ::
    quiet e 28 :: loopLog e m a (j+8) n

def copyLog (e : Env) (m : Lantern.Reference.Memory) (a : Args) :=
  writeLog e 17 (prevCount a) :: writeLog e 18 (currCount a) :: quiet e 19 ::
    quiet e 20 :: quiet e 21 :: quiet e 22 :: loopLog e m a 0 (blocks8 (span m a))

def missLog (e : Env) := [quiet e 32,quiet e 33]

def roomLog (e : Env) (m : Lantern.Reference.Memory) (a : Args) :=
  quiet e 15 ::
    quiet e 16 :: if currOff m a - prevOff m a < span m a then missLog e else copyLog e m a

def scanLog (e : Env) (m : Lantern.Reference.Memory) (a : Args) (i : Nat) : Nat → List Event
  | 0 => roomLog e m a
  | n+1 => readLog e 10 (curr m a+pos m a i) :: quiet e 11 ::
    quiet e 12 :: quiet e 13 :: quiet e 14 :: scanLog e m a (i+1) n

def footprint (e : Env) (m : Lantern.Reference.Memory) (a : Args) :=
  quiet e 0 :: readLog e 1 (a.state+head a.preset) :: readLog e 2 (a.state+head a.preset+16) :: readLog e 3 (a.state+head a.preset+24) ::
    quiet e 4 :: quiet e 5 :: quiet e 6 :: quiet e 7 ::
    quiet e 8 :: quiet e 9 :: scanLog e m a 0 (count m a)
private theorem predecessor (n : Nat) : addr (n+1) - 1 = addr n := by
  unfold addr
  rw [BitVec.ofNat_add]
  exact BitVec.add_sub_cancel ..

private theorem nz {n : Nat} (h : n < 2^64) : addr n ≠ 0 ↔ n ≠ 0 := by
  rw [Ne,← BitVec.toNat_inj,BitVec.toNat_ofNat,Nat.mod_eq_of_lt h,show (0 : Lantern.Reference.Address).toNat = 0 from rfl]

private theorem moveEq (p : Program) (s : State) :
    p.evalInst move s = (put s 8 (get s 6)).advancePC := by
  simp [move,Program.evalInst,execInstWithSvc,execLogicalShift,evalLogical,
    shiftVal,shift64,State.writeReg,State.readReg,show s.readReg64 .xzr = 0#64 from rfl]
  <;> rfl

private theorem done {e : Env} {m : Lantern.Reference.Memory} {a : Args}
    (he : Entry m a) (ha : admitted e m a) (hit : sufficient m a)
    (s29 : State) (H29 : Ready e a 29 s29)
    (pref : Prefix m a (8*blocks8 (span m a)) s29.mem.read8) :
    Runs e m a s29 (endLog e a) := by
  obtain ⟨s30,step29,H30,w,_⟩ := storeNext ha (s := s29) H29 .xzr 3 0 a.out 0
    (by decide) rfl (by rw [H29.out,BitVec.add_zero]) rfl (by decide) he.outFits (fun _ r => .inl r)
  have ok := pref.finish he hit (Lantern.Reference.ParticipationRecordUpdates.words he) w
  obtain ⟨f,walk,post⟩ := finish0 ha _ H30 ok
  exact ⟨f,step29 _ _ (walk),post⟩


private theorem copyLoop {e : Env} {m : Lantern.Reference.Memory} {a : Args}
    (he : Entry m a) (ha : admitted e m a) (hit : sufficient m a)
    (n j : Nat) (lim : j+8*(n+1) = 8*blocks8 (span m a))
    (s23 : State) (H23 : Ready e a 23 s23)
    (pref : Prefix m a j s23.mem.read8) (ptr : get s23 5 = addr (prev m a+j))
    (src : get s23 8 = addr (curr m a+j)) (cnt : get s23 7 = addr (n+1)) :
    Runs e m a s23 (loopLog e m a j (n+1)) := by
  induction n using Nat.strongRecOn generalizing j s23 with
  | ind n ih =>
  rw [loopLog]
  have h := bounds he hit
  have inside : Inside a (curr m a+j) 8 := currInside h (by omega)
  have dst : Inside a (prev m a+j) 8 := prevInside h (by omega)
  obtain ⟨step23,H24⟩ := readStep ha (s := s23) H23 10 8 0 (curr m a+j)
    (by decide) (by decide) rfl (by rw [src,BitVec.add_zero]) (fun _ hj => inside.atByte he hj)
  let s24 := (put s23 10 (addr (u64At s23.mem.read8 (curr m a+j)))).advancePC
  obtain ⟨s25,step24,H25,w,keep⟩ := storeNext ha (s := s24) H24 (r 10) 5 0 (prev m a+j)
    (u64At s23.mem.read8 (curr m a+j)) (by decide) rfl
    (by simp (config := {decide := true}) only [s24, getNext, getPutSame, getPutOther, getPc, getPS, ptr, BitVec.add_zero] <;> rfl)
    (by change get s24 10 = _;simp (config := {decide := true}) only [s24, getNext, getPutSame, getPutOther, getPc, getPS] <;> rfl)
    (u64At_lt ..) (dst.fits he) dst.wr
  have next := pref.copyWord h (by omega) w
  let s26 := (put s25 5 (addr (prev m a+j+8))).advancePC
  obtain ⟨step25,H26⟩ := logicalStep ha (s := s25) H25 5 (addr (prev m a+j+8))
    (by decide) (by decide) (immOp .ADD 5 5 8) rfl (by
      change (put s25 5 (AddWithCarry64 (get s25 5) 8 false).1).advancePC = _
      rw [addWithCarry64_false_res]
      have h : get s25 5 = addr (prev m a+j) := by simp (config := {decide := true}) only [s24, getNext, getPutSame, getPutOther, getPc, getPS, keep, ptr] <;> rfl
      rw [h];simp only [addr,BitVec.ofNat_add];rfl)
    (Event.mk.injEq .. |>.mpr ⟨H25.pc,H25.sp,rfl,rfl⟩) rfl rfl
  let s27 := (put s26 8 (addr (curr m a+j+8))).advancePC
  obtain ⟨step26,H27⟩ := logicalStep ha (s := s26) H26 8 (addr (curr m a+j+8))
    (by decide) (by decide) (immOp .ADD 8 8 8) rfl (by
      change (put s26 8 (AddWithCarry64 (get s26 8) 8 false).1).advancePC = _
      rw [addWithCarry64_false_res]
      have h : get s26 8 = addr (curr m a+j) := by simp (config := {decide := true}) only [s26, getNext, getPutSame, getPutOther, getPc, getPS, keep, s24, src] <;> rfl
      rw [h];simp only [addr,BitVec.ofNat_add];rfl)
    (Event.mk.injEq .. |>.mpr ⟨H26.pc,H26.sp,rfl,rfl⟩) rfl rfl
  let s28 := (put s27 7 (addr n)).advancePC
  obtain ⟨step27,H28⟩ := logicalStep ha (s := s27) H27 7 (addr n)
    (by decide) (by decide) (immOp .SUB 7 7 1) rfl (by
      change (put s27 7 (AddWithCarry64 (get s27 7) (~~~1) true).1).advancePC = _
      rw [subResult]
      have h : get s27 7 = addr (n+1) := by simp (config := {decide := true}) only [s27, s26, getNext, getPutSame, getPutOther, getPc, getPS, keep, s24, cnt] <;> rfl
      rw [h,predecessor])
    (Event.mk.injEq .. |>.mpr ⟨H27.pc,H27.sp,rfl,rfl⟩) rfl rfl
  have cn : get s28 7 = addr n := by simp (config := {decide := true}) only [s28, getNext, getPutSame, getPutOther, getPc, getPS] <;> rfl
  have step28 : Fragment e s28
      (if addr n ≠ 0 then s28.setPC (s28.pc+(-20)) else s28.advancePC) (quiet e 28) :=
    one (s := s28) (i := ⟨28,by decide⟩) ha.1 H28.mem.loaded H28.running H28.pc
      rfl rfl (by
        change (if !(get s28 7 == 0) then s28.setPC (s28.pc+(-20)) else s28.advancePC) = _
        simp only [cn, Bool.not_eq_true', beq_eq_false_iff_ne] <;> rfl)
      (Event.mk.injEq .. |>.mpr ⟨H28.pc,H28.sp,rfl,rfl⟩)
  have rest : Runs e m a (if addr n ≠ 0 then s28.setPC (s28.pc+(-20)) else s28.advancePC)
      (loopLog e m a (j+8) n) := by
    cases n with
    | zero =>
      rw [ite_eq_right (by decide),loopLog]
      apply done he ha hit _ H28.follow (by rw [← lim];exact next)
    | succ k =>
      have ub := spanBound he
      unfold blocks8 at lim
      rw [ite_eq_left ((nz (by omega)).mpr (by omega))]
      apply ih k (by omega) (j+8) (by unfold blocks8;omega) _ (H28.jump (-20) (by decide)) next
      · simp (config := {decide := true}) only [s28, s27, s26, getNext, getPutSame, getPutOther, getPc, getPS, keep, s24, Nat.add_assoc] <;> rfl
      · simp (config := {decide := true}) only [s28, s27, s26, getNext, getPutSame, getPutOther, getPc, getPS, keep, s24, Nat.add_assoc] <;> rfl
      · simp (config := {decide := true}) only [s28, s27, s26, getNext, getPutSame, getPutOther, getPc, getPS, keep, s24, cn] <;> rfl
  obtain ⟨f,walk,post⟩ := rest
  exact ⟨f,step23 _ _ (step24 _ _ (step25 _ _ (step26 _ _ (step27 _ _ (step28 _ _ (walk)))))),post⟩
private theorem copy {e : Env} {m : Lantern.Reference.Memory} {a : Args}
    (he : Entry m a) (ha : admitted e m a) (hit : sufficient m a)
    (s17 : State) (H17 : Ready e a 17 s17) (mem : s17.mem.read8 = m)
    (base : get s17 4 = addr (a.state+head a.preset/4096*4096))
    (pr : get s17 5 = addr (prevOff m a)) (cu : get s17 6 = addr (curr m a))
    (nc : get s17 7 = addr (count m a)) (nv : get s17 12 = addr (span m a)) :
    Runs e m a s17 (copyLog e m a) := by
  unfold copyLog
  have ub := spanBound he
  have pi : Inside a (prevCount a) 8 := fixedInside he (by unfold prevCount;omega)
  have ci : Inside a (currCount a) 8 := fixedInside he (by unfold currCount;omega)
  obtain ⟨s18,step17,H18,w1,k18⟩ := storeNext ha (s := s17) H17 (r 7) 4 (head a.preset%4096+8)
    (prevCount a) (count m a) (by decide) rfl
    (by rw [base,← BitVec.ofNat_add];unfold prevCount;congr 1;omega)
    nc (u64At_lt ..) (pi.fits he) pi.wr
  obtain ⟨s19,step18,H19,w2,k19⟩ := storeNext ha (s := s18) H18 .xzr 4 (head a.preset%4096+24)
    (currCount a) 0 (by decide) rfl
    (by rw [k18,base,← BitVec.ofNat_add];unfold currCount;congr 1;omega)
    rfl (by decide) (ci.fits he) ci.wr
  rw [mem] at w1
  have pref := start he w1 w2
  let s20 := (put s19 5 (addr (prev m a))).advancePC
  obtain ⟨step19,H20⟩ := logicalStep ha (s := s19) H19 5 (addr (prev m a))
    (by decide) (by decide) (regOp .ADD (r 5) (r 0) (r 5)) rfl (by
      rw [addRegStep,H19.right]
      rw [k19,k18,pr,← BitVec.ofNat_add];rfl)
    (Event.mk.injEq .. |>.mpr ⟨H19.pc,H19.sp,rfl,rfl⟩) rfl rfl
  let s21 := (put s20 7 (addr (blocks8 (span m a)))).advancePC
  obtain ⟨step20,H21⟩ := logicalStep ha (s := s20) H20 7 (addr (blocks8 (span m a)))
    (by decide) (by decide) (.bitfield .W64 .UBFM (r 7) (r 12) 3 63) rfl (by
      change (put s20 7 (get s20 12 >>> 3)).advancePC = _
      have t : get s20 12 = addr (span m a) := by simp (config := {decide := true}) only [s20, getNext, getPutSame, getPutOther, getPc, getPS, k19, k18, nv] <;> rfl
      rw [t]
      have eq : addr (span m a) >>> 3 = addr (blocks8 (span m a)) := by
        apply BitVec.eq_of_toNat_eq
        have := he.aligned
        simp only [BitVec.toNat_ushiftRight,BitVec.toNat_ofNat,Nat.mod_eq_of_lt (show span m a < 2^64 by omega),Nat.shiftRight_eq_div_pow,blocks8]
        rw [Nat.mod_eq_of_lt (show (span m a+7)/8 < 2^64 by omega)]
        omega
      rw [eq])
    (Event.mk.injEq .. |>.mpr ⟨H20.pc,H20.sp,rfl,rfl⟩) rfl rfl
  let s22 := (put s21 8 (addr (curr m a))).advancePC
  obtain ⟨step21,H22⟩ := logicalStep ha (s := s21) H21 8 (addr (curr m a))
    (by decide) (by decide) (move) rfl (by
      rw [moveEq]; simp (config := {decide := true}) only [s21, s20, getNext, getPutSame, getPutOther, getPc, getPS, k19, k18, cu] <;> rfl)
    (Event.mk.injEq .. |>.mpr ⟨H21.pc,H21.sp,rfl,rfl⟩) rfl rfl
  have cn : get s22 7 = addr (blocks8 (span m a)) := by simp (config := {decide := true}) only [s22, s21, s20, getNext, getPutSame, getPutOther, getPc, getPS] <;> rfl
  have step22 : Fragment e s22 (e.prog.evalInst (.cbz .W64 false (r 7) 28) s22) (quiet e 22) :=
    one (s := s22) (i := ⟨22,by decide⟩) ha.1 H22.mem.loaded H22.running H22.pc
      rfl rfl rfl (Event.mk.injEq .. |>.mpr ⟨H22.pc,H22.sp,rfl,rfl⟩)
  have br22 : e.prog.evalInst (.cbz .W64 false (r 7) 28) s22 =
      if blocks8 (span m a) = 0 then s22.setPC (s22.pc+28) else s22.advancePC := by
    change (if get s22 7 == 0 then s22.setPC (s22.pc+28) else s22.advancePC) = _
    simp only [cn,beq_iff_eq,← BitVec.toNat_inj,BitVec.toNat_ofNat,
      Nat.mod_eq_of_lt (show blocks8 (span m a) < 2^64 by unfold blocks8;omega),
      show (0 : Lantern.Reference.Address).toNat = 0 from rfl]
  rw [br22] at step22
  cases eq : blocks8 (span m a) with
  | zero =>
    rw [ite_eq_left (eq)] at step22
    let s29 := s22.setPC (s22.pc+(28))
    have H29 : Ready e a 29 s29 := H22.jump (28) (by decide)
    rw [loopLog]
    have rest : Runs e m a s29 (endLog e a) := by
      apply done he ha hit _ H29 (by rw [eq];exact pref)
    obtain ⟨f,walk,post⟩ := rest
    exact ⟨f,step17 _ _ (step18 _ _ (step19 _ _ (step20 _ _ (step21 _ _ (step22 _ _ (walk)))))),post⟩
  | succ n =>
    rw [ite_eq_right (show ¬blocks8 (span m a) = 0 by omega)] at step22
    let s23 := s22.advancePC
    have H23 : Ready e a 23 s23 := H22.follow
    have rest : Runs e m a s23 (loopLog e m a 0 (n+1)) := by
      apply copyLoop he ha hit n 0 (by rw [eq,Nat.zero_add]) _ H23 pref
      · simp (config := {decide := true}) only [s23, s22, s21, s20, getNext, getPutSame, getPutOther, getPc, getPS, k19, k18, pr, Nat.add_zero] <;> rfl
      · simp (config := {decide := true}) only [s23, s22, s21, s20, getNext, getPutSame, getPutOther, getPc, getPS, k19, k18, cu, Nat.add_zero] <;> rfl
      · simp only [s23,getNext,cn,eq]
    obtain ⟨f,walk,post⟩ := rest
    exact ⟨f,step17 _ _ (step18 _ _ (step19 _ _ (step20 _ _ (step21 _ _ (step22 _ _ (walk)))))),post⟩

private theorem commit {e : Env} {m : Lantern.Reference.Memory} {a : Args}
    (he : Entry m a) (ha : admitted e m a)
    (s15 : State) (H15 : Ready e a 15 s15) (mem : s15.mem.read8 = m)
    (base : get s15 4 = addr (a.state+head a.preset/4096*4096))
    (pr : get s15 5 = addr (prevOff m a)) (cu : get s15 6 = addr (curr m a))
    (nc : get s15 7 = addr (count m a)) (room : get s15 8 = addr (currOff m a - prevOff m a)) (nv : get s15 12 = addr (span m a)) :
    Runs e m a s15 (roomLog e m a) := by
  unfold roomLog
  let s16 := (s15.setPState (AddWithCarry64 (addr (currOff m a - prevOff m a)) (~~~(addr (span m a))) true).2).advancePC
  have step15 : Fragment e s15 s16 (quiet e 15) :=
    one (s := s15) (i := ⟨15,by decide⟩) ha.1 H15.mem.loaded H15.running H15.pc
      rfl rfl (by
        change e.prog.evalInst (regOp .SUBS .xzr (r 8) (r 12)) s15 = _
        rw [cmpStep]
        rw [room,nv])
      (Event.mk.injEq .. |>.mpr ⟨H15.pc,H15.sp,rfl,rfl⟩)
  have H16 : Ready e a 16 s16 := H15.flags _
  have ub : currOff m a - prevOff m a < 2^64 := by have : currOff m a < 2^64 := u64At_lt ..;omega
  have step16 : Fragment e s16 (e.prog.evalInst (.bCond .CC 64) s16) (quiet e 16) :=
    one (s := s16) (i := ⟨16,by decide⟩) ha.1 H16.mem.loaded H16.running H16.pc
      rfl rfl rfl (Event.mk.injEq .. |>.mpr ⟨H16.pc,H16.sp,rfl,rfl⟩)
  have br16 : e.prog.evalInst (.bCond .CC 64) s16 =
      if currOff m a - prevOff m a < span m a then s16.setPC (s16.pc+64) else s16.advancePC := by
    change (if ConditionHolds .CC (AddWithCarry64 (addr (currOff m a - prevOff m a)) (~~~(addr (span m a))) true).2 then s16.setPC (s16.pc+64) else s16.advancePC) = _
    simp only [condCC,decide_eq_true_eq,BitVec.lt_def,BitVec.toNat_ofNat,
      Nat.mod_eq_of_lt ub,Nat.mod_eq_of_lt (show span m a < 2^64 by have := spanBound he;omega)]
  rw [br16] at step16
  by_cases bad : currOff m a - prevOff m a < span m a
  · rw [ite_eq_left bad]
    rw [ite_eq_left (bad)] at step16
    let s32 := s16.setPC (s16.pc+(64))
    have H32 : Ready e a 32 s32 := H16.jump (64) (by decide)
    have ok : Post m a 1 s32.mem.read8 := by
      change Post m a 1 s15.mem.read8
      rw [mem];exact postError (by unfold sufficient;omega)
    obtain ⟨f,walk,post⟩ := finish1 ha _ H32 ok
    exact ⟨f,step15 _ _ (step16 _ _ (walk)),post⟩
  rw [ite_eq_right bad]
  rw [ite_eq_right (bad)] at step16
  let s17 := s16.advancePC
  have H17 : Ready e a 17 s17 := H16.follow
  have hit : sufficient m a := by unfold sufficient;omega
  have rest : Runs e m a s17 (copyLog e m a) := by
    apply copy he ha hit s17 H17 mem
    · simp (config := {decide := true}) only [s17, s16, getNext, getPutSame, getPutOther, getPc, getPS, base] <;> rfl
    · simp (config := {decide := true}) only [s17, s16, getNext, getPutSame, getPutOther, getPc, getPS, pr] <;> rfl
    · simp (config := {decide := true}) only [s17, s16, getNext, getPutSame, getPutOther, getPc, getPS, cu] <;> rfl
    · simp (config := {decide := true}) only [s17, s16, getNext, getPutSame, getPutOther, getPc, getPS, nc] <;> rfl
    · simp (config := {decide := true}) only [s17, s16, getNext, getPutSame, getPutOther, getPc, getPS, nv] <;> rfl
  obtain ⟨f,walk,post⟩ := rest
  exact ⟨f,step15 _ _ (step16 _ _ (walk)),post⟩

private theorem scan {e : Env} {m : Lantern.Reference.Memory} {a : Args}
    (he : Entry m a) (ha : admitted e m a)
    (n i : Nat) (lim : i+(n+1) = count m a)
    (s10 : State) (H10 : Ready e a 10 s10) (mem : s10.mem.read8 = m)
    (base : get s10 4 = addr (a.state+head a.preset/4096*4096))
    (pr : get s10 5 = addr (prevOff m a)) (cu : get s10 6 = addr (curr m a))
    (nc : get s10 7 = addr (count m a)) (room : get s10 8 = addr (currOff m a - prevOff m a))
    (src : get s10 11 = addr (curr m a + pos m a i))
    (acc : get s10 12 = addr (pos m a i)) (cnt : get s10 9 = addr (n+1)) :
    Runs e m a s10 (scanLog e m a i (n+1)) := by
  induction n using Nat.strongRecOn generalizing i s10 with
  | ind n ih =>
  rw [scanLog]
  have inside := posInside he (i := i) (by omega)
  obtain ⟨step10,H11⟩ := readStep ha (s := s10) H10 10 11 0 (curr m a+pos m a i)
    (by decide) (by decide) rfl (by rw [src,BitVec.add_zero])
    (fun _ hj => inside.atByte he hj)
  have val10 : u64At s10.mem.read8 (curr m a+pos m a i) = u64At m (curr m a+pos m a i) := by rw [mem]
  rw [val10] at step10 H11
  let s11 := (put s10 10 (addr (u64At m (curr m a+pos m a i)))).advancePC
  let s12 := (put s11 11 (addr (curr m a+pos m a (i+1)))).advancePC
  obtain ⟨step11,H12⟩ := logicalStep ha (s := s11) H11 11 (addr (curr m a+pos m a (i+1)))
    (by decide) (by decide) (regOp .ADD (r 11) (r 11) (r 10)) rfl (by
      rw [addRegStep]
      simp (config := {decide := true}) only [s11, getNext, getPutSame, getPutOther, getPc, getPS, src, next, ← BitVec.ofNat_add, Nat.add_assoc] <;> rfl)
    (Event.mk.injEq .. |>.mpr ⟨H11.pc,H11.sp,rfl,rfl⟩) rfl rfl
  let s13 := (put s12 12 (addr (pos m a (i+1)))).advancePC
  obtain ⟨step12,H13⟩ := logicalStep ha (s := s12) H12 12 (addr (pos m a (i+1)))
    (by decide) (by decide) (regOp .ADD (r 12) (r 12) (r 10)) rfl (by
      rw [addRegStep]
      simp (config := {decide := true}) only [s12, s11, getNext, getPutSame, getPutOther, getPc, getPS, acc, next, ← BitVec.ofNat_add, Nat.add_assoc] <;> rfl)
    (Event.mk.injEq .. |>.mpr ⟨H12.pc,H12.sp,rfl,rfl⟩) rfl rfl
  let s14 := (put s13 9 (addr n)).advancePC
  obtain ⟨step13,H14⟩ := logicalStep ha (s := s13) H13 9 (addr n)
    (by decide) (by decide) (immOp .SUB 9 9 1) rfl (by
      change (put s13 9 (AddWithCarry64 (get s13 9) (~~~1) true).1).advancePC = _
      rw [subResult]
      have h : get s13 9 = addr (n+1) := by simp (config := {decide := true}) only [s13, s12, s11, getNext, getPutSame, getPutOther, getPc, getPS, cnt] <;> rfl
      rw [h,predecessor])
    (Event.mk.injEq .. |>.mpr ⟨H13.pc,H13.sp,rfl,rfl⟩) rfl rfl
  have cn : get s14 9 = addr n := by simp (config := {decide := true}) only [s14, getNext, getPutSame, getPutOther, getPc, getPS] <;> rfl
  have step14 : Fragment e s14
      (if addr n ≠ 0 then s14.setPC (s14.pc+(-16)) else s14.advancePC) (quiet e 14) :=
    one (s := s14) (i := ⟨14,by decide⟩) ha.1 H14.mem.loaded H14.running H14.pc
      rfl rfl (by
        change (if !(get s14 9 == 0) then s14.setPC (s14.pc+(-16)) else s14.advancePC) = _
        simp only [cn, Bool.not_eq_true', beq_eq_false_iff_ne] <;> rfl)
      (Event.mk.injEq .. |>.mpr ⟨H14.pc,H14.sp,rfl,rfl⟩)
  have rest : Runs e m a (if addr n ≠ 0 then s14.setPC (s14.pc+(-16)) else s14.advancePC)
      (scanLog e m a (i+1) n) := by
    cases n with
    | zero =>
      rw [ite_eq_right (by decide),scanLog]
      apply commit he ha _ H14.follow mem
      · simp (config := {decide := true}) only [s14, s13, s12, s11, getNext, getPutSame, getPutOther, getPc, getPS, base] <;> rfl
      · simp (config := {decide := true}) only [s14, s13, s12, s11, getNext, getPutSame, getPutOther, getPc, getPS, pr] <;> rfl
      · simp (config := {decide := true}) only [s14, s13, s12, s11, getNext, getPutSame, getPutOther, getPc, getPS, cu] <;> rfl
      · simp (config := {decide := true}) only [s14, s13, s12, s11, getNext, getPutSame, getPutOther, getPc, getPS, nc] <;> rfl
      · simp (config := {decide := true}) only [s14, s13, s12, s11, getNext, getPutSame, getPutOther, getPc, getPS, room] <;> rfl
      · have eq : span m a = pos m a (i+1) := by unfold span;rw [← lim]
        simp (config := {decide := true}) only [s14, s13, s12, s11, getNext, getPutSame, getPutOther, getPc, getPS, eq] <;> rfl
    | succ k =>
      have ub := countBound m a
      rw [ite_eq_left ((nz (by omega)).mpr (by omega))]
      apply ih k (by omega) (i+1) (by omega) _ (H14.jump (-16) (by decide)) mem
      · simp (config := {decide := true}) only [s14, s13, s12, s11, getNext, getPutSame, getPutOther, getPc, getPS, base] <;> rfl
      · simp (config := {decide := true}) only [s14, s13, s12, s11, getNext, getPutSame, getPutOther, getPc, getPS, pr] <;> rfl
      · simp (config := {decide := true}) only [s14, s13, s12, s11, getNext, getPutSame, getPutOther, getPc, getPS, cu] <;> rfl
      · simp (config := {decide := true}) only [s14, s13, s12, s11, getNext, getPutSame, getPutOther, getPc, getPS, nc] <;> rfl
      · simp (config := {decide := true}) only [s14, s13, s12, s11, getNext, getPutSame, getPutOther, getPc, getPS, room] <;> rfl
      · simp (config := {decide := true}) only [s14, s13, s12, s11, getNext, getPutSame, getPutOther, getPc, getPS, src] <;> rfl
      · simp (config := {decide := true}) only [s14, s13, s12, s11, getNext, getPutSame, getPutOther, getPc, getPS, acc] <;> rfl
      · simp (config := {decide := true}) only [s14, s13, s12, s11, getNext, getPutSame, getPutOther, getPc, getPS, cn] <;> rfl
  obtain ⟨f,walk,post⟩ := rest
  exact ⟨f,step10 _ _ (step11 _ _ (step12 _ _ (step13 _ _ (step14 _ _ (walk))))),post⟩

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
  have val3 : u64At s3.mem.read8 (a.state+head a.preset+24) = count m a := by change u64At s0.mem.read8 _ = _;rw [mem];rfl
  rw [val3] at step3 H4
  let s4 := (put s3 7 (addr (count m a))).advancePC
  let s5 := (put s4 8 (addr (currOff m a - prevOff m a))).advancePC
  obtain ⟨step4,H5⟩ := logicalStep ha (s := s4) H4 8 (addr (currOff m a - prevOff m a))
    (by decide) (by decide) (regOp .SUB (r 8) (r 6) (r 5)) rfl (by
      rw [subRegStep]; simp (config := {decide := true}) only [s4, s3, s2, s1, getNext, getPutSame, getPutOther, getPc, getPS, subNat h1] <;> rfl)
    (Event.mk.injEq .. |>.mpr ⟨H4.pc,H4.sp,rfl,rfl⟩) rfl rfl
  let s6 := (put s5 6 (addr (curr m a))).advancePC
  obtain ⟨step5,H6⟩ := logicalStep ha (s := s5) H5 6 (addr (curr m a))
    (by decide) (by decide) (regOp .ADD (r 6) (r 0) (r 6)) rfl (by
      rw [addRegStep,H5.right]; simp (config := {decide := true}) only [s5, s4, s3, s2, s1, getNext, getPutSame, getPutOther, getPc, getPS, curr, addr, BitVec.ofNat_add] <;> rfl)
    (Event.mk.injEq .. |>.mpr ⟨H5.pc,H5.sp,rfl,rfl⟩) rfl rfl
  let s7 := (put s6 11 (addr (curr m a))).advancePC
  obtain ⟨step6,H7⟩ := logicalStep ha (s := s6) H6 11 (addr (curr m a))
    (by decide) (by decide) (.logicalShift .W64 .ORR (r 11) .xzr (r 6) .LSL 0) rfl (by
      have t : get s6 6 = addr (curr m a) := by simp (config := {decide := true}) only [s6, s5, s4, s3, s2, s1, getNext, getPutSame, getPutOther, getPc, getPS] <;> rfl
      simp [Program.evalInst,execInstWithSvc,execLogicalShift,evalLogical,
        shiftVal,shift64,State.writeReg,State.readReg,show s6.readReg64 .xzr = 0#64 from rfl,← t]
      <;> rfl)
    (Event.mk.injEq .. |>.mpr ⟨H6.pc,H6.sp,rfl,rfl⟩) rfl rfl
  let s8 := (put s7 9 (addr (count m a))).advancePC
  obtain ⟨step7,H8⟩ := logicalStep ha (s := s7) H7 9 (addr (count m a))
    (by decide) (by decide) (.logicalShift .W64 .ORR (r 9) .xzr (r 7) .LSL 0) rfl (by
      have t : get s7 7 = addr (count m a) := by simp (config := {decide := true}) only [s7, s6, s5, s4, s3, s2, s1, getNext, getPutSame, getPutOther, getPc, getPS] <;> rfl
      simp [Program.evalInst,execInstWithSvc,execLogicalShift,evalLogical,
        shiftVal,shift64,State.writeReg,State.readReg,show s7.readReg64 .xzr = 0#64 from rfl,← t]
      <;> rfl)
    (Event.mk.injEq .. |>.mpr ⟨H7.pc,H7.sp,rfl,rfl⟩) rfl rfl
  let s9 := (put s8 12 (0)).advancePC
  obtain ⟨step8,H9⟩ := logicalStep ha (s := s8) H8 12 (0)
    (by decide) (by decide) (movZ 12 0) rfl (by
      rfl)
    (Event.mk.injEq .. |>.mpr ⟨H8.pc,H8.sp,rfl,rfl⟩) rfl rfl
  have cn : get s9 9 = addr (count m a) := by simp (config := {decide := true}) only [s9, s8, getNext, getPutSame, getPutOther, getPc, getPS] <;> rfl
  have step9 : Fragment e s9 (e.prog.evalInst (.cbz .W64 false (r 9) 24) s9) (quiet e 9) :=
    one (s := s9) (i := ⟨9,by decide⟩) ha.1 H9.mem.loaded H9.running H9.pc
      rfl rfl rfl (Event.mk.injEq .. |>.mpr ⟨H9.pc,H9.sp,rfl,rfl⟩)
  have br9 : e.prog.evalInst (.cbz .W64 false (r 9) 24) s9 =
      if count m a = 0 then s9.setPC (s9.pc+24) else s9.advancePC := by
    change (if get s9 9 == 0 then s9.setPC (s9.pc+24) else s9.advancePC) = _
    simp only [cn,beq_iff_eq,← BitVec.toNat_inj,BitVec.toNat_ofNat,
      Nat.mod_eq_of_lt (countBound m a), show (0 : Lantern.Reference.Address).toNat = 0 from rfl]
  rw [br9] at step9
  have z : pos m a 0 = 0 := by unfold pos;rfl
  cases eq : count m a with
  | zero =>
    rw [ite_eq_left (eq)] at step9
    let s15 := s9.setPC (s9.pc+(24))
    have H15 : Ready e a 15 s15 := H9.jump (24) (by decide)
    rw [scanLog]
    have rest : Runs e m a s15 (roomLog e m a) := by
      apply commit he ha _ H15 mem
      · simp (config := {decide := true}) only [s9, s8, s7, s6, s5, s4, s3, s2, s1, getNext, getPutSame, getPutOther, getPc, getPS, s15] <;> rfl
      · simp (config := {decide := true}) only [s9, s8, s7, s6, s5, s4, s3, s2, s1, getNext, getPutSame, getPutOther, getPc, getPS, s15] <;> rfl
      · simp (config := {decide := true}) only [s9, s8, s7, s6, s5, s4, s3, s2, s1, getNext, getPutSame, getPutOther, getPc, getPS, s15] <;> rfl
      · simp (config := {decide := true}) only [s9, s8, s7, s6, s5, s4, s3, s2, s1, getNext, getPutSame, getPutOther, getPc, getPS, s15] <;> rfl
      · simp (config := {decide := true}) only [s9, s8, s7, s6, s5, s4, s3, s2, s1, getNext, getPutSame, getPutOther, getPc, getPS, s15] <;> rfl
      · simp (config := {decide := true}) only [s9, s8, s7, s6, s5, s4, s3, s2, s1, getNext, getPutSame, getPutOther, getPc, getPS, s15, span, eq, z] <;> rfl
    obtain ⟨f,walk,post⟩ := rest
    exact ⟨f,step0 _ _ (step1 _ _ (step2 _ _ (step3 _ _ (step4 _ _ (step5 _ _ (step6 _ _ (step7 _ _ (step8 _ _ (step9 _ _ (walk)))))))))),post⟩
  | succ n =>
    rw [ite_eq_right (show ¬count m a = 0 by omega)] at step9
    let s10 := s9.advancePC
    have H10 : Ready e a 10 s10 := H9.follow
    have rest : Runs e m a s10 (scanLog e m a 0 (n+1)) := by
      apply scan he ha n 0 (by omega) _ H10 mem
      · simp (config := {decide := true}) only [s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, getNext, getPutSame, getPutOther, getPc, getPS] <;> rfl
      · simp (config := {decide := true}) only [s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, getNext, getPutSame, getPutOther, getPc, getPS] <;> rfl
      · simp (config := {decide := true}) only [s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, getNext, getPutSame, getPutOther, getPc, getPS] <;> rfl
      · simp (config := {decide := true}) only [s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, getNext, getPutSame, getPutOther, getPc, getPS] <;> rfl
      · simp (config := {decide := true}) only [s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, getNext, getPutSame, getPutOther, getPc, getPS] <;> rfl
      · simp (config := {decide := true}) only [s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, getNext, getPutSame, getPutOther, getPc, getPS, z, Nat.add_zero] <;> rfl
      · simp (config := {decide := true}) only [s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, getNext, getPutSame, getPutOther, getPc, getPS, z, Nat.add_zero] <;> rfl
      · simp (config := {decide := true}) only [s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, getNext, getPutSame, getPutOther, getPc, getPS, ← eq, Nat.add_zero] <;> rfl
    obtain ⟨f,walk,post⟩ := rest
    exact ⟨f,step0 _ _ (step1 _ _ (step2 _ _ (step3 _ _ (step4 _ _ (step5 _ _ (step6 _ _ (step7 _ _ (step8 _ _ (step9 _ _ (walk)))))))))),post⟩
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



private theorem loopSafe {e : Env} {a : Args} {m : Lantern.Reference.Memory}
    (hit : Bounds m a) (j n : Nat) (lim : j+8*n = 8*blocks8 (span m a)) :
    Safe e a (loopLog e m a j n) (3+6*n) := by
  induction n generalizing j with
  | zero =>
    have nil : Safe e a [] 0 := ⟨by simp,rfl,by simp,by simp⟩
    exact (((nil.skip 31).skip 30).out 29 (.inl rfl))
  | succ n ih =>
    rw [loopLog]
    have h23 : Inside a (curr m a+j) 8 := currInside hit (by omega)
    have h24 : Inside a (prev m a+j) 8 := prevInside hit (by omega)
    have r := ih (j+8) (by omega)
    exact (((((((r.skip 28).skip 27).skip 26).skip 25).out 24 (.inr h24)).read 23 h23)).raise (by omega)

theorem safety (e : Env) (m : Lantern.Reference.Memory) (a : Args) (he : Entry m a) :
    Safe e a (footprint e m a) (stepBound m a) := by
  have nil : Safe e a [] 0 := ⟨by simp,rfl,by simp,by simp⟩
  have miss : Safe e a (missLog e) 2 := ((nil.skip 33).skip 32)
  have h1 : Inside a (a.state+head a.preset) 8 := fixedInside he (by omega)
  have h2 : Inside a (a.state+head a.preset+16) 8 := fixedInside he (by omega)
  have h3 : Inside a (a.state+head a.preset+24) 8 := fixedInside he (by omega)
  have h17 : Inside a (prevCount a) 8 := fixedInside he (by simp only [prevCount,currCount] <;> omega)
  have h18 : Inside a (currCount a) 8 := fixedInside he (by simp only [prevCount,currCount] <;> omega)
  have first : Safe e a (if currOff m a - prevOff m a < span m a then missLog e else copyLog e m a)
      (9+6*blocks8 (span m a)) := by
    split
    · exact miss.raise (by omega)
    · next pr =>
      have hit := bounds he (show sufficient m a by unfold sufficient;omega)
      have r := loopSafe (e := e) hit 0 (blocks8 (span m a)) (by omega)
      exact (((((((r.skip 22).skip 21).skip 20).skip 19).out 18 (.inr h18)).out 17 (.inr h17))).raise (by omega)
  have scan (n i : Nat) (lim : i+n = count m a) :
      Safe e a (scanLog e m a i n) (11+5*n+6*blocks8 (span m a)) := by
    induction n generalizing i with
    | zero => exact (((first.skip 16).skip 15)).raise (by omega)
    | succ n ih =>
      have h10 := posInside he (i := i) (by omega)
      have r := ih (i+1) (by omega)
      exact ((((((r.skip 14).skip 13).skip 12).skip 11).read 10 h10)).raise (by omega)
  have r := scan (count m a) 0 (by omega)
  exact (((((((((((r.skip 9).skip 8).skip 7).skip 6).skip 5).skip 4).read 3 h3).read 2 h2).read 1 h1).skip 0)).raise (by unfold stepBound;omega)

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
  obtain ⟨p,c,n,r,u⟩ := sameHeader he (fun q h => hm q h (fun x => x))
  have loop (j i : Nat) : loopLog e₁ m₁ a j i = loopLog e₂ m₂ a j i := by
    induction i generalizing j with
    | zero => simp only [loopLog,endLog,writeLog,quiet,pcAt,hp.1,hp.2.2.2.2.2.1]
    | succ i ih => simp only [loopLog,ih,quiet,readLog,writeLog,prev,curr,p,c,pcAt,hp.1,hp.2.2.2.2.2.1]
  have scan (k i : Nat) (lim : i+k = count m₁ a) : scanLog e₁ m₁ a i k = scanLog e₂ m₂ a i k := by
    induction k generalizing i with
    | zero => simp only [scanLog,roomLog,copyLog,missLog,loop,p,c,r,readLog,writeLog,quiet,pcAt,hp.1,hp.2.2.2.2.2.1] <;> rfl
    | succ k ih =>
      have eq := ih (i+1) (by omega)
      simp only [scanLog,eq,quiet,readLog,curr,c,u i (by omega),pcAt,hp.1,hp.2.2.2.2.2.1]
  have eq := scan (count m₁ a) 0 (by omega)
  rw [n] at eq
  simp only [footprint,eq,n,readLog,quiet,pcAt,hp.1,hp.2.2.2.2.2.1]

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

abbrev ControlTrace := Lantern.Reference.ParticipationRecordUpdates.ControlTrace machine controlExecution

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
  cells := fun p => if sampleBase.toNat ≤ p.toNat ∧ p.toNat < sampleBase.toNat + 136 then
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
  refine ⟨(sampleEnv), (sampleMem).read8, sampleArgs, ?_, ?_⟩
  · change Entry (sampleMem).read8 sampleArgs
    constructor
    · constructor <;> (try simp only [Fits,Apart]) <;> decide
    all_goals first
      | (intro i hi; change i < 0 at hi;omega)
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
      change 0x37b040 ≤ q.toNat ∧ q.toNat < 0x37b040 + 136 at h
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


end Lantern.Proofs.ARM64.lantern_process_participation_record_updates

namespace Lantern.ARM64.lantern_process_participation_record_updates

abbrev machine := Lantern.Proofs.ARM64.lantern_process_participation_record_updates.machine
abbrev stepBound := Lantern.Proofs.ARM64.lantern_process_participation_record_updates.stepBound

theorem equal : Lantern.Reference.ParticipationRecordUpdates.spec.Equal .arm64 stepBound machine :=
  Lantern.Proofs.ARM64.lantern_process_participation_record_updates.equal

theorem publicTrace : Lantern.Reference.ParticipationRecordUpdates.spec.PublicTrace machine :=
  Lantern.Proofs.ARM64.lantern_process_participation_record_updates.publicTrace

theorem nonVacuity : ∃ e m a, Lantern.Reference.ParticipationRecordUpdates.spec.entry m a ∧ machine.admissible e m a :=
  Lantern.Proofs.ARM64.lantern_process_participation_record_updates.nonVacuity

theorem controlTrace : Lantern.Proofs.ARM64.lantern_process_participation_record_updates.ControlTrace :=
  Lantern.Proofs.ARM64.lantern_process_participation_record_updates.controlTrace

end Lantern.ARM64.lantern_process_participation_record_updates
