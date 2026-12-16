import LanternProofs.ARM64.lantern_seen_size.TailOps
import LanternProofs.ARM64.lantern_store_size.Execution
import LanternReference.GetMaxPayloadGasLimit
import LanternReference.Ancestor
import LanternModels.ARM64.lantern_ancestorImage
import LanternProofs.ARM64.lantern_app_store_slot.Loop

namespace Lantern.ARM64.Ancestor

open Arm64 Lantern.Contract Lantern.Models Lantern.Models.ARM64
open Lantern.Reference Lantern.Reference.Ancestor
open Lantern.Proofs.ARM64.Contract Lantern.Proofs.ARM64.Helpers Lantern.Proofs.ARM64.Helpers.Mem
open Lantern.Proofs.ARM64.lantern_app_store_slot
  (r get put load movZ regOp retInst event loadStep movZStep immOp subResult cmpStep subC subZ addRegStep subRegStep retStep
    getPutSame getPutOther getNext getPc pcAt advancePcAt pcForward)

set_option linter.unusedSimpArgs false
set_option maxHeartbeats 2400000
set_option maxRecDepth 6144

private abbrev contract := spec


abbrev stepBound (_m : Lantern.Reference.Memory) (a : Args) := 8*a.size+10

def words (p : Shape) := match p with
  | .mainnet => lantern_ancestor.words0
  | .mainnetG => lantern_ancestor.words1
  | .minimal => lantern_ancestor.words2
  | .minimalG => lantern_ancestor.words3

private abbrev field (dst base : Nat) (off : BitVec 64) : Instr :=
  .ldr .W64 .X64 false (r dst) (.Offset (r base) off)

private abbrev nodeAddr : Instr := .dataProc3 .W64 .MADD (r 5) (r 1) (r 8) (r 4)
private abbrev publish (src : Nat) (off : BitVec 64) : Instr := .str .X64 (r src) (.Offset (r 3) off)
private abbrev testLast : Instr := .addSubImm .W64 .ADDS .xzr (r 1) 1 false

def instrs (p : Shape) : Array Instr :=
  #[field 4 0 264,regOp .ADD (r 4) (r 0) (r 4),field 7 1 8,field 1 1 0,field 2 2 0,
    movZ 8 (BitVec.ofNat 16 p.bytes),nodeAddr,field 6 5 64,regOp .SUBS .xzr (r 6) (r 2),
    .bCond .LS 28,(if p.gloas then field 7 5 256 else movZ 7 2),field 1 5 80,
    testLast,.bCond .NE (-28),movZ 0 33,retInst,publish 1 0,publish 7 8,movZ 0 0,retInst]

theorem decoded (p : Shape) (i : Fin 20) : decode (words p)[i.val]! = some (instrs p)[i.val]! := by
  cases p <;> decide +revert

def program (e : Env) (p : Shape) : Program := .ofWords e.base (words p).toList

structure Image (e : Env) (p : Shape) : Prop where
  offset : e.entryOffset = 0
  size : e.textBytes = 80
  prog : e.prog = program e p
  mkEvent : e.mkEvent = event

def admitted (e : Env) (m : Lantern.Reference.Memory) (a : Args) : Prop :=
  Image e a.shape ∧ Admissible (argsList a) 0 (spec.readable m a) (spec.writable m a) e m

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
    (placed : e.prog.CodeLoaded s.mem) {i : Fin 20} (pc : s.pc = pcAt e i.val) :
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

private theorem codeAfterStore {e : Env} {p : Shape} (h : Image e p) {mem : Arm64.Memory} {out : Nat}
    (hf : Fits out 8) (v : BitVec 64) (apart : ∀ p, Within out 8 p → ¬image e p)
    (hc : e.prog.CodeLoaded mem) : e.prog.CodeLoaded (mem.write64 (addr out) v) := by
  rw [Program.CodeLoaded] at hc ⊢
  obtain ⟨hal, hfit, hcells⟩ := hc
  refine ⟨hal, hfit, fun i hi => ?_⟩
  obtain ⟨hread, hp, hl⟩ := hcells i hi
  have hsize : e.prog.code.length = 80 := by
    rw [h.prog, program, ofWords_code_length]
    cases p <;> decide
  have hbase : e.prog.base = e.base := by rw [h.prog, program]; rfl
  have hout : ¬Within out 8 (e.prog.base + addr i) := fun hw => by
    apply apart _ hw
    rw [hbase, hsize] at hfit
    have hi' : i < 80 := hsize ▸ hi
    unfold image Within
    rw [h.size, hbase, BitVec.toNat_add, BitVec.toNat_ofNat,
      Nat.mod_eq_of_lt (by omega : i < 2 ^ 64), Nat.mod_eq_of_lt (by omega)]
    omega
  refine ⟨?_, ?_, ?_⟩
  · rwa [read8_write64_outside _ out hf v _ hout]
  · rwa [perm_write64]
  · exact isLazyFree_write64_false _ _ _ _ hl

local instance : Inhabited Event := ⟨⟨0, 0, [], none⟩⟩

private theorem uintRead (e : Env) {m : Lantern.Reference.Memory} {a : Args}
    (ha : admitted e m a) (p : Nat) : e.state.mem.read64 (addr p) = addr (u64At m p) := by
  apply BitVec.eq_of_toNat_eq
  rw [read64_toNat_eq_u64At _ _ ha.2.memory, BitVec.toNat_ofNat,
    Nat.mod_eq_of_lt (SeenSize.u64At_lt m p)]

private abbrev Fragment (e : Env) (s t : State) (ev : Event) : Prop :=
  ∀ f events, DWalk e.prog e.mkEvent 0 t f events → DWalk e.prog e.mkEvent 0 s f (ev :: events)

private theorem one {e : Env} {s t : State} {ev : Event} {i : Fin 20}
    {p : Shape} (hi : Image e p) (hc : e.prog.CodeLoaded s.mem) (hr : s.status = .Running)
    (hp : s.pc = pcAt e i.val) (noRet : isReturn (instrs p)[i.val]! = false)
    (noCall : isCall (instrs p)[i.val]! = false)
    (step : e.prog.evalInst (instrs p)[i.val]! s = t)
    (observed : event (instrs p)[i.val]! s = ev) : Fragment e s t ev := by
  intro f events walk
  have hw := dwalk_flat_step (prog := e.prog) (mkEv := e.mkEvent) (t := f) (evs := events)
    hr (fetch hi hc hp) noRet noCall
  rw [step, show e.mkEvent (instrs p)[i.val]! s = ev by rw [hi.mkEvent, observed]] at hw
  exact hw walk

private structure Ready (e : Env) (a : Args) (i : Nat) (s : State) : Prop where
  pc : s.pc = pcAt e i
  running : s.status = .Running
  mem : s.mem = e.state.mem
  sp : s.sp = e.state.sp
  fp : floatingState s = floatingState e.state
  right : get s 0 = addr a.store
  out : get s 3 = addr a.out
  saved : ∀ k, 18 ≤ k → k ≤ 30 → get s k = get e.state k

def quiet (e : Env) (i : Nat) : Event := ⟨pcAt e i, e.state.sp, [], none⟩



def writeLog (e : Env) (i p : Nat) : Event :=
  ⟨pcAt e i,e.state.sp,[⟨true,addr p,8⟩],none⟩

def finishLog (e : Env) (a : Args) : List Event :=
  [writeLog e 16 a.out,writeLog e 17 (a.out+8),quiet e 18,quiet e 19]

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
    (hi : i < 20) (op : (instrs a.shape)[i]! = field dst base (addr off))
    (loc : get s base + addr off = addr p)
    (permit : ∀ j : Nat, j < 8 → Readable a (addr p + addr j)) :
    let b := (put s dst (addr (u64At m p))).advancePC
    Fragment e s b (readLog e i p) ∧ Ready e a (i+1) b := by
  intro b
  have perm : s.mem.canRead (get s base + addr off) 8 = true := by
    rw [loc,h.mem]
    exact canRead8_of_canRead1 _ _ (fun j hj => ha.2.readPerm _ (permit j hj))
  constructor
  · apply one (i := ⟨i,hi⟩) ha.1 (h.mem.symm ▸ ha.2.loaded) h.running h.pc
    all_goals simp only [op]
    · rfl
    · rfl
    · rw [loadField _ _ _ _ _ perm,loc,h.mem,uintRead e ha]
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
    (hi : i < 20) (op : Instr) (hw : (instrs a.shape)[i]! = op)
    (heval : e.prog.evalInst op s = (put s dst v).advancePC)
    (hQuiet : event op s = quiet e i) (hx : isReturn op = false) (hy : isCall op = false) :
    let b := (put s dst v).advancePC
    Fragment e s b (quiet e i) ∧ Ready e a (i+1) b := by
  intro b
  constructor
  · apply one (i := ⟨i,hi⟩) ha.1 (h.mem.symm ▸ ha.2.loaded) h.running h.pc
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
    (k src off p n : Nat) (small : k < 20) (pc : b.pc = pcAt e k)
    (op : (instrs a.shape)[k]! = publish src (addr off)) (ptr : get b 3 + addr off = addr p)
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


private theorem miss {e : Env} {a : Args} {m : Lantern.Reference.Memory}
    (he : Entry m a) (ha : admitted e m a) (b : State) (h : Ready e a 14 b)
    (noneEq : ref m a = none) : Runs e m a b [quiet e 14, quiet e 15] := by
  have pc := h.pc
  have loaded : e.prog.CodeLoaded b.mem := h.mem.symm ▸ ha.2.loaded
  let d := (put b 0 33).advancePC
  let f := d.setPC (ret e)
  have pd : d.pc = pcAt e 15 := advancePcAt (s := put b 0 33) pc
  have saved (k : Nat) (lo : 18 ≤ k) (up : k ≤ 30) : get d k = get e.state k := by
    have same : get b k = get b k := rfl
    simp only [d,getNext,getPutOther _ _ _ _ (apartReg lo up (by decide : 0 < 18)),same]
    exact h.saved k lo up
  have last : e.prog.evalInst retInst d = f := by
    rw [retStep,saved 30 (by decide) (by decide)]
    rfl
  have fetched := fetch (s := d) (i := ⟨15,by decide⟩) ha.1 loaded pd
  change _ = some retInst at fetched
  have done := DWalk.last (s := d) (prog := e.prog) (mkEv := e.mkEvent) h.running
    fetched (by rfl) (by rw [last]; exact h.running)
  have obs : e.mkEvent retInst d = quiet e 15 := by
    rw [ha.1.mkEvent]
    exact Event.mk.injEq .. |>.mpr ⟨pd,h.sp,rfl,rfl⟩
  rw [last,obs] at done

  have third : Fragment e b d (quiet e 14) :=
    one (s := b) (i := ⟨14,by decide⟩) ha.1 loaded h.running pc rfl rfl
      (movZStep e.prog b 0 33) (Event.mk.injEq .. |>.mpr ⟨pc,h.sp,rfl,rfl⟩)
  refine ⟨f,third _ _ done,⟨⟨⟨rfl,h.sp,?_,?_⟩,h.fp⟩,h.running,?_,?_⟩,?_⟩
  · intro j lo up
    exact saved j (by omega) (by omega)
  · exact saved 18 (by decide) (by decide)
  · change ∀ x, b.mem.perm x = e.state.mem.perm x; rw [h.mem]; exact fun _ => rfl
  · change ∀ x, e.state.mem.isLazyFree x = false → b.mem.isLazyFree x = false
    rw [h.mem]; exact fun _ hx => hx
  · simp only [f,d,getPc,getNext,getPutSame _ 0 _ (by decide)]
    have mem : b.mem.read8 = m := by rw [h.mem];exact funext ha.2.memory
    change Post m a 33 b.mem.read8
    rw [mem];exact postMiss he noneEq

private theorem finish {e : Env} {a : Args} {m : Lantern.Reference.Memory}
    (he : Entry m a) (ha : admitted e m a) (b : State) (h : Ready e a 16 b)
    (i p : Nat) (index : get b 1 = addr i) (payload : get b 7 = addr p)
    (hit : ref m a = some (i,p)) : Runs e m a b (finishLog e a) := by
  have loaded : e.prog.CodeLoaded b.mem := h.mem.symm ▸ ha.2.loaded
  have valid := validAnswer he _ _ _ he.current he.valid hit
  have fit := he.outFits
  unfold Fits at fit
  have perm (q) (w : Writable a q) : b.mem.canWrite q 1 = true := by
    rw [h.mem]; exact (ha.2.writePerm q w).2
  obtain ⟨st1,loaded1,w⟩ := emit ha loaded h.running h.sp 16 1 0 a.out i (by decide) h.pc
    rfl ((BitVec.add_zero _).trans h.out) index (Nat.lt_trans valid.1 (sizeBound he)) (by unfold Fits;omega)
    perm (by unfold Writable Within;intros;omega)
  let s := (b.setMem (b.mem.write64 (addr a.out) (addr i))).advancePC
  have ps : s.pc = pcAt e 17 := advancePcAt (s := b.setMem _) h.pc
  have perm' (q) (w : Writable a q) : s.mem.canWrite q 1 = true := by
    have ok := perm q w
    change (b.mem.write64 (addr a.out) (addr i)).canWrite q 1 = true
    simpa [Arm64.Memory.canWrite,Arm64.Memory.allPerm,Arm64.Memory.allNoLazyFree,perm_write64] using ok
  have loc : get s 3 + addr 8 = addr (a.out+8) := by
    rw [show get s 3 = _ from h.out]; exact (BitVec.ofNat_add ..).symm
  obtain ⟨st2,loaded2,z⟩ := emit ha (b := s) loaded1 h.running h.sp 17 7 8 (a.out+8) p
    (by decide) ps rfl loc payload (by omega) (by unfold Fits;omega) perm'
    (by unfold Writable Within;intros;omega)
  let c := (s.setMem (s.mem.write64 (addr (a.out+8)) (addr p))).advancePC
  have pc : c.pc = pcAt e 18 := advancePcAt (s := s.setMem _) ps
  let d := (put c 0 0).advancePC
  let f := d.setPC (ret e)
  have pd : d.pc = pcAt e 19 := advancePcAt (s := put c 0 0) pc
  have saved (k : Nat) (lo : 18 ≤ k) (up : k ≤ 30) : get d k = get e.state k := by
    have same : get c k = get b k := rfl
    simp only [d,getNext,getPutOther _ _ _ _ (apartReg lo up (by decide : 0 < 18)),same]
    exact h.saved k lo up
  have last : e.prog.evalInst retInst d = f := by
    rw [retStep,saved 30 (by decide) (by decide)]
    rfl
  have fetched := fetch (s := d) (i := ⟨19,by decide⟩) ha.1 loaded2 pd
  change _ = some retInst at fetched
  have done := DWalk.last (s := d) (prog := e.prog) (mkEv := e.mkEvent) h.running
    fetched (by rfl) (by rw [last]; exact h.running)
  have obs : e.mkEvent retInst d = quiet e 19 := by
    rw [ha.1.mkEvent]
    exact Event.mk.injEq .. |>.mpr ⟨pd,h.sp,rfl,rfl⟩
  rw [last,obs] at done

  have third : Fragment e c d (quiet e 18) :=
    one (s := c) (i := ⟨18,by decide⟩) ha.1 loaded2 h.running pc rfl rfl
      (movZStep e.prog c 0 0) (Event.mk.injEq .. |>.mpr ⟨pc,h.sp,rfl,rfl⟩)
  refine ⟨f,st1 _ _ (st2 _ _ (third _ _ done)),⟨⟨⟨rfl,h.sp,?_,?_⟩,h.fp⟩,h.running,?_,?_⟩,?_⟩
  · intro j lo up
    exact saved j (by omega) (by omega)
  · exact saved 18 (by decide) (by decide)
  · intro x
    change ((b.mem.write64 (addr a.out) (addr i)).write64 (addr (a.out+8)) (addr p)).perm x = _
    rw [perm_write64,perm_write64,h.mem]
  · intro x hx
    change ((b.mem.write64 (addr a.out) (addr i)).write64 (addr (a.out+8)) (addr p)).isLazyFree x = _
    rw [h.mem]
    exact isLazyFree_write64_false _ _ _ _ (isLazyFree_write64_false _ _ _ _ hx)
  · simp only [f,d,getPc,getNext,getPutSame _ 0 _ (by decide)]
    have mem : b.mem.read8 = m := by rw [h.mem];exact funext ha.2.memory
    rw [mem] at w
    exact postHit he hit w z

def missLog (e : Env) := [quiet e 14, quiet e 15]

def walkLogRest (e : Env) (m : Lantern.Reference.Memory) (a : Args) (i : Nat) (tail : List Event) :=
  readLog e 11 (row a i+80) :: quiet e 12 :: quiet e 13 ::
      (if parent m a i = missing then missLog e else tail)

def walkLog (e : Env) (m : Lantern.Reference.Memory) (a : Args) : Nat → Nat → List Event
  | 0, _ => []
  | fuel+1, i => quiet e 6 :: readLog e 7 (row a i+64) :: quiet e 8 ::
      quiet e 9 :: (if height m a i ≤ target m a then finishLog e a
      else (if a.shape.gloas then readLog e 10 (row a i+256) else quiet e 10) :: walkLogRest e m a i (walkLog e m a fuel (parent m a i)))

def footprint (e : Env) (m : Lantern.Reference.Memory) (a : Args) :=
  readLog e 0 (a.store+264) :: quiet e 1 :: readLog e 2 (a.node+8) ::
      readLog e 3 (a.node) :: readLog e 4 (a.slot) :: quiet e 5 ::
      walkLog e m a a.size (index m a)


private theorem word (m : Lantern.Reference.Memory) (p : Nat) :
    (addr (u64At m p)).toNat = u64At m p := Nat.mod_eq_of_lt (SeenSize.u64At_lt ..)

private theorem parentEq (m : Lantern.Reference.Memory) (a : Args) (i : Nat) :
    addr (parent m a i) = -1#64 ↔ parent m a i = missing := by
  rw [← BitVec.toNat_inj,parent,word]
  rfl

private theorem rowAddr (a : Args) (i : Nat) :
    addr (a.store + start) + addr i * addr a.shape.bytes = addr (row a i) := by
  rw [shapeBytes,← BitVec.ofNat_mul,← BitVec.ofNat_add,row,offset,Nat.add_assoc]


private def Chain (e : Env) (m : Lantern.Reference.Memory) (a : Args) (fuel i p : Nat) :=
  ∀ s, Ready e a 6 s →
    get s 1 = addr i → get s 7 = addr p → get s 2 = addr (target m a) →
    get s 4 = addr (a.store+start) → get s 8 = addr a.shape.bytes →
    Runs e m a s (walkLog e m a fuel i)

private theorem testLastStep (p : Program) (s : State) :
    p.evalInst testLast s = (s.setPState (AddWithCarry64 (get s 1) 1#64 false).2).advancePC := by
  rfl

private theorem isPresent (x : BitVec 64) :
    ConditionHolds .NE (AddWithCarry64 x 1#64 false).2 = decide (x ≠ -1#64) := by
  simp only [ConditionHolds,AddWithCarry64]
  apply Bool.eq_iff_iff.mpr
  simp
  bv_omega

private theorem descend {e : Env} {m : Lantern.Reference.Memory} {a : Args}
    (he : Entry m a) (ha : admitted e m a) (fuel i : Nat) (live : i < a.size)
    (go : parent m a i ≠ missing → Chain e m a fuel (parent m a i) (inherited m a i))
    (bad : parent m a i = missing → ref m a = none)
    (s11 : State) (H11 : Ready e a 11 s11) (ptr : get s11 5 = addr (row a i))
    (slot : get s11 2 = addr (target m a)) (base : get s11 4 = addr (a.store+start))
    (strideReg : get s11 8 = addr a.shape.bytes)
    (status : get s11 7 = addr (inherited m a i)) :
    Runs e m a s11 (walkLogRest e m a i (walkLog e m a fuel (parent m a i))) := by
  have fit := bounds he live
  unfold walkLogRest
  let s12 := (put s11 1 (addr (u64At m (row a i+80)))).advancePC
  obtain ⟨step11,H12⟩ := readStep ha (s := s11) H11 1 5 80 (row a i+80)
    (by decide) (by decide) rfl (by rw [ptr,← BitVec.ofNat_add])
    (fun _ hj => by rw [row,Nat.add_assoc];exact Or.inl (addr_within_sub he.storeFit (by omega : (offset a i+80)+8 ≤ a.extent) hj))
  let s13 := (s12.setPState (AddWithCarry64 (addr (parent m a i)) 1#64 false).2).advancePC
  have step12 : Fragment e s12 s13 (quiet e 12) :=
    one (s := s12) (i := ⟨12,by decide⟩) ha.1 (H12.mem.symm ▸ ha.2.loaded) H12.running H12.pc
      rfl rfl (by
        change e.prog.evalInst testLast s12 = _
        rw [testLastStep]
        simp (config := {decide := true}) only [s12, getPc, getPS, getNext, getPutSame, getPutOther, s13, parent])
      (Event.mk.injEq .. |>.mpr ⟨H12.pc,H12.sp,rfl,rfl⟩)
  have H13 : Ready e a 13 s13 := H12.flags _
  have step13 : Fragment e s13 (e.prog.evalInst (.bCond .NE (-28)) s13) (quiet e 13) :=
    one (s := s13) (i := ⟨13,by decide⟩) ha.1 (H13.mem.symm ▸ ha.2.loaded) H13.running H13.pc
      rfl rfl rfl (Event.mk.injEq .. |>.mpr ⟨H13.pc,H13.sp,rfl,rfl⟩)
  have br : e.prog.evalInst (.bCond .NE (-28)) s13 =
      if parent m a i ≠ missing then s13.setPC (s13.pc+(-28)) else s13.advancePC := by
    change (if ConditionHolds .NE (AddWithCarry64 (addr (parent m a i)) 1#64 false).2 then
      s13.setPC (s13.pc+(-28)) else s13.advancePC) = _
    simp only [isPresent,decide_eq_true_eq,ne_eq,parentEq]
  rw [br] at step13
  by_cases lost : parent m a i = missing
  case pos =>
    rw [ite_eq_right (fun h => h lost)] at step13
    simp only [ite_eq_left lost]
    obtain ⟨f,walk,post⟩ := miss he ha _ H13.follow (bad lost)
    exact ⟨f,step11 _ _ (step12 _ _ (step13 _ _ (walk))),post⟩

  rw [ite_eq_left lost] at step13
  simp only [ite_eq_right lost]
  have H6 : Ready e a 6 (s13.setPC (s13.pc+(-28))) := H13.jump (-28) (by decide)
  obtain ⟨f,walk,post⟩ := go lost _ H6
      (by simp (config := {decide := true}) only [s13, s12, getPc, getPS, getNext, getPutSame, getPutOther, slot, base, strideReg, status, parent] <;> rfl)
      (by simp (config := {decide := true}) only [s13, s12, getPc, getPS, getNext, getPutSame, getPutOther, slot, base, strideReg, status, parent] <;> rfl)
      (by simp (config := {decide := true}) only [s13, s12, getPc, getPS, getNext, getPutSame, getPutOther, slot, base, strideReg, status, parent] <;> rfl)
      (by simp (config := {decide := true}) only [s13, s12, getPc, getPS, getNext, getPutSame, getPutOther, slot, base, strideReg, status, parent] <;> rfl)
      (by simp (config := {decide := true}) only [s13, s12, getPc, getPS, getNext, getPutSame, getPutOther, slot, base, strideReg, status, parent] <;> rfl)
  exact ⟨f,step11 _ _ (step12 _ _ (step13 _ _ (walk))),post⟩

private theorem inheritStep {e : Env} {m : Lantern.Reference.Memory} {a : Args}
    (he : Entry m a) (ha : admitted e m a) (fuel i : Nat) (live : i < a.size)
    (go : parent m a i ≠ missing → Chain e m a fuel (parent m a i) (inherited m a i))
    (bad : parent m a i = missing → ref m a = none)
    (s10 : State) (H10 : Ready e a 10 s10) (ptr : get s10 5 = addr (row a i))
    (slot : get s10 2 = addr (target m a)) (base : get s10 4 = addr (a.store+start))
    (strideReg : get s10 8 = addr a.shape.bytes)
    : Runs e m a s10 ((if a.shape.gloas then readLog e 10 (row a i+256) else quiet e 10) ::
      walkLogRest e m a i (walkLog e m a fuel (parent m a i))) := by
  have fit := bounds he live
  by_cases hg : a.shape.gloas = true
  case pos =>
    rw [ite_eq_left hg]
    let s11 := (put s10 7 (addr (u64At m (row a i+256)))).advancePC
    obtain ⟨step10,H11⟩ := readStep ha (s := s10) H10 7 5 256 (row a i+256)
      (by decide) (by decide) (by simp only [instrs,hg,ite_true];rfl) (by rw [ptr,← BitVec.ofNat_add])
      (fun _ hj => by rw [row,Nat.add_assoc];exact Or.inl (addr_within_sub he.storeFit (by omega : (offset a i+256)+8 ≤ a.extent) hj))
    obtain ⟨f,walk,post⟩ := descend he ha fuel i live go bad _ H11
        (by simp (config := {decide := true}) only [s11, getPc, getPS, getNext, getPutSame, getPutOther, base, slot, strideReg, ptr, inherited, ← shapeFork, hg] <;> rfl)
        (by simp (config := {decide := true}) only [s11, getPc, getPS, getNext, getPutSame, getPutOther, base, slot, strideReg, ptr, inherited, ← shapeFork, hg] <;> rfl)
        (by simp (config := {decide := true}) only [s11, getPc, getPS, getNext, getPutSame, getPutOther, base, slot, strideReg, ptr, inherited, ← shapeFork, hg] <;> rfl)
        (by simp (config := {decide := true}) only [s11, getPc, getPS, getNext, getPutSame, getPutOther, base, slot, strideReg, ptr, inherited, ← shapeFork, hg] <;> rfl)
        (by simp (config := {decide := true}) only [s11, getPc, getPS, getNext, getPutSame, getPutOther, base, slot, strideReg, ptr, inherited, ← shapeFork, hg] <;> rfl)
    exact ⟨f,step10 _ _ (walk),post⟩

  rw [ite_eq_right hg]
  let s11 := (put s10 7 (2#64)).advancePC
  obtain ⟨step10,H11⟩ := logicalStep ha (s := s10) H10 7 (2#64)
    (by decide) (by decide) (movZ 7 2) (by simp [instrs,hg]) (by
      exact movZStep _ _ 7 2)
    (Event.mk.injEq .. |>.mpr ⟨H10.pc,H10.sp,rfl,rfl⟩) rfl rfl
  obtain ⟨f,walk,post⟩ := descend he ha fuel i live go bad _ H11
      (by simp (config := {decide := true}) only [s11, getPc, getPS, getNext, getPutSame, getPutOther, base, slot, strideReg, ptr, inherited, ← shapeFork, hg] <;> rfl)
      (by simp (config := {decide := true}) only [s11, getPc, getPS, getNext, getPutSame, getPutOther, base, slot, strideReg, ptr, inherited, ← shapeFork, hg] <;> rfl)
      (by simp (config := {decide := true}) only [s11, getPc, getPS, getNext, getPutSame, getPutOther, base, slot, strideReg, ptr, inherited, ← shapeFork, hg] <;> rfl)
      (by simp (config := {decide := true}) only [s11, getPc, getPS, getNext, getPutSame, getPutOther, base, slot, strideReg, ptr, inherited, ← shapeFork, hg] <;> rfl)
      (by simp (config := {decide := true}) only [s11, getPc, getPS, getNext, getPutSame, getPutOther, base, slot, strideReg, ptr, inherited, ← shapeFork, hg] <;> rfl)
  exact ⟨f,step10 _ _ (walk),post⟩

private theorem inspect {e : Env} {m : Lantern.Reference.Memory} {a : Args}
    (he : Entry m a) (ha : admitted e m a) (fuel i p : Nat) (live : i < a.size)
    (correct : ref m a = walk m a (fuel+1) i p)
    (go : ¬ height m a i ≤ target m a → parent m a i ≠ missing →
      Chain e m a fuel (parent m a i) (inherited m a i)) : Chain e m a (fuel+1) i p := by
  intro s6 H6 idx status slot base strideReg
  have fit := bounds he live
  rw [walk] at correct
  rw [walkLog]
  let s7 := (put s6 5 (addr (row a i))).advancePC
  obtain ⟨step6,H7⟩ := logicalStep ha (s := s6) H6 5 (addr (row a i))
    (by decide) (by decide) (nodeAddr) rfl (by
      change (put s6 5 (get s6 4 + get s6 1 * get s6 8)).advancePC = _
      rw [base,idx,strideReg,rowAddr])
    (Event.mk.injEq .. |>.mpr ⟨H6.pc,H6.sp,rfl,rfl⟩) rfl rfl
  let s8 := (put s7 6 (addr (u64At m (row a i+64)))).advancePC
  obtain ⟨step7,H8⟩ := readStep ha (s := s7) H7 6 5 64 (row a i+64)
    (by decide) (by decide) rfl (by simp (config := {decide := true}) only [s7, getPc, getPS, getNext, getPutSame, getPutOther, ← BitVec.ofNat_add])
    (fun _ hj => by rw [row,Nat.add_assoc];exact Or.inl (addr_within_sub he.storeFit (by omega : (offset a i+64)+8 ≤ a.extent) hj))
  let s9 := (s8.setPState (AddWithCarry64 (addr (height m a i)) (~~~(addr (target m a))) true).2).advancePC
  have step8 : Fragment e s8 s9 (quiet e 8) :=
    one (s := s8) (i := ⟨8,by decide⟩) ha.1 (H8.mem.symm ▸ ha.2.loaded) H8.running H8.pc
      rfl rfl (by
        change e.prog.evalInst (regOp .SUBS .xzr (r 6) (r 2)) s8 = _
        rw [cmpStep]
        simp (config := {decide := true}) only [s8, s7, getPc, getPS, getNext, getPutSame, getPutOther, s9, height, slot])
      (Event.mk.injEq .. |>.mpr ⟨H8.pc,H8.sp,rfl,rfl⟩)
  have H9 : Ready e a 9 s9 := H8.flags _
  have step9 : Fragment e s9 (e.prog.evalInst (.bCond .LS 28) s9) (quiet e 9) :=
    one (s := s9) (i := ⟨9,by decide⟩) ha.1 (H9.mem.symm ▸ ha.2.loaded) H9.running H9.pc
      rfl rfl rfl (Event.mk.injEq .. |>.mpr ⟨H9.pc,H9.sp,rfl,rfl⟩)
  have br : e.prog.evalInst (.bCond .LS 28) s9 =
      if height m a i ≤ target m a then s9.setPC (s9.pc+28) else s9.advancePC := by
    change (if ConditionHolds .LS (AddWithCarry64 (addr (height m a i)) (~~~(addr (target m a))) true).2 then
      s9.setPC (s9.pc+28) else s9.advancePC) = _
    simp only [condLS,decide_eq_true_eq,height,target,word] <;> rfl
  rw [br] at step9
  by_cases stop : height m a i ≤ target m a
  case pos =>
    rw [ite_eq_left stop] at step9
    simp only [ite_eq_left stop] at correct ⊢
    have H16 : Ready e a 16 (s9.setPC (s9.pc+28)) := H9.jump 28 (by decide)
    obtain ⟨f,walk,post⟩ := finish he ha _ H16 i p
      (by simp (config := {decide := true}) only [s9, s8, s7, getPc, getPS, getNext, getPutSame, getPutOther, idx, status] <;> rfl)
      (by simp (config := {decide := true}) only [s9, s8, s7, getPc, getPS, getNext, getPutSame, getPutOther, idx, status] <;> rfl) correct
    exact ⟨f,step6 _ _ (step7 _ _ (step8 _ _ (step9 _ _ (walk)))),post⟩

  rw [ite_eq_right stop] at step9
  simp only [ite_eq_right stop] at correct ⊢
  obtain ⟨f,walk,post⟩ := inheritStep he ha fuel i live (go stop)
    (fun h => by rw [correct,ite_eq_left h]) _ H9.follow
      (by simp (config := {decide := true}) only [s9, s8, s7, getPc, getPS, getNext, getPutSame, getPutOther, base, slot, strideReg] <;> rfl)
      (by simp (config := {decide := true}) only [s9, s8, s7, getPc, getPS, getNext, getPutSame, getPutOther, base, slot, strideReg] <;> rfl)
      (by simp (config := {decide := true}) only [s9, s8, s7, getPc, getPS, getNext, getPutSame, getPutOther, base, slot, strideReg] <;> rfl)
      (by simp (config := {decide := true}) only [s9, s8, s7, getPc, getPS, getNext, getPutSame, getPutOther, base, slot, strideReg] <;> rfl)
  exact ⟨f,step6 _ _ (step7 _ _ (step8 _ _ (step9 _ _ (walk)))),post⟩

private theorem loop {e : Env} {m : Lantern.Reference.Memory} {a : Args}
    (he : Entry m a) (ha : admitted e m a) (fuel i p : Nat) (live : i < a.size) (enough : i < fuel)
    (correct : ref m a = walk m a fuel i p) :
    Chain e m a fuel i p := by
  induction fuel generalizing i p with
  | zero => omega
  | succ fuel ih =>
    apply inspect he ha fuel i p live correct
    intro stop present
    have lt := (he.order i live).resolve_left present
    exact ih (parent m a i) (inherited m a i) (by omega) (by omega)
      (by rw [correct,walk,ite_eq_right stop,ite_eq_right present])

theorem execution (e : Env) (m : Lantern.Reference.Memory) (a : Args)
    (he : Entry m a) (ha : admitted e m a) :
    Runs e m a e.state (footprint e m a) := by
  let s0 := e.state
  have H0 : Ready e a 0 s0 :=
    ⟨by simpa [s0,pcAt,ha.1.offset] using ha.2.pc,ha.2.running,rfl,rfl,rfl,
      ha.2.argRegs 0 (by simp [argsList]),ha.2.argRegs 3 (by simp [argsList]),fun _ _ _ => rfl⟩
  have base : get s0 0 = addr a.store := ha.2.argRegs 0 (by simp [argsList])
  have node : get s0 1 = addr a.node := ha.2.argRegs 1 (by simp [argsList])
  have slot : get s0 2 = addr a.slot := ha.2.argRegs 2 (by simp [argsList])
  have fit := bounds he he.current
  unfold offset start at fit
  let s1 := (put s0 4 (addr (u64At m (a.store+264)))).advancePC
  obtain ⟨step0,H1⟩ := readStep ha (s := s0) H0 4 0 264 (a.store+264)
    (by decide) (by decide) rfl (by rw [H0.right,← BitVec.ofNat_add])
    (fun _ hj => Or.inl (addr_within_sub he.storeFit (by omega : 264+8 ≤ a.extent) hj))
  let s2 := (put s1 4 (addr (a.store+start))).advancePC
  obtain ⟨step1,H2⟩ := logicalStep ha (s := s1) H1 4 (addr (a.store+start))
    (by decide) (by decide) (regOp .ADD (r 4) (r 0) (r 4)) rfl (by
      rw [addRegStep]
      simp (config := {decide := true}) only [s1, getPc, getPS, getNext, getPutSame, getPutOther, s2, base, he.blocks, BitVec.ofNat_add])
    (Event.mk.injEq .. |>.mpr ⟨H1.pc,H1.sp,rfl,rfl⟩) rfl rfl
  let s3 := (put s2 7 (addr (u64At m (a.node+8)))).advancePC
  obtain ⟨step2,H3⟩ := readStep ha (s := s2) H2 7 1 8 (a.node+8)
    (by decide) (by decide) rfl (by simp (config := {decide := true}) only [s2, s1, getPc, getPS, getNext, getPutSame, getPutOther, node, ← BitVec.ofNat_add])
    (fun _ hj => Or.inr (Or.inl (addr_within_sub he.nodeFit (by decide : 8+8 ≤ 16) hj)))
  let s4 := (put s3 1 (addr (u64At m (a.node)))).advancePC
  obtain ⟨step3,H4⟩ := readStep ha (s := s3) H3 1 1 0 (a.node)
    (by decide) (by decide) rfl (by simp (config := {decide := true}) only [s3, s2, s1, getPc, getPS, getNext, getPutSame, getPutOther, node, BitVec.add_zero])
    (fun _ hj => Or.inr (Or.inl (addr_within_sub he.nodeFit (by decide : 0+8 ≤ 16) hj)))
  let s5 := (put s4 2 (addr (u64At m (a.slot)))).advancePC
  obtain ⟨step4,H5⟩ := readStep ha (s := s4) H4 2 2 0 (a.slot)
    (by decide) (by decide) rfl (by simp (config := {decide := true}) only [s4, s3, s2, s1, getPc, getPS, getNext, getPutSame, getPutOther, slot, BitVec.add_zero])
    (fun _ hj => Or.inr (Or.inr (addr_within_sub he.slotFit (by decide : 0+8 ≤ 8) hj)))
  let s6 := (put s5 8 (addr a.shape.bytes)).advancePC
  obtain ⟨step5,H6⟩ := logicalStep ha (s := s5) H5 8 (addr a.shape.bytes)
    (by decide) (by decide) (movZ 8 (BitVec.ofNat 16 a.shape.bytes)) rfl (by
      rw [movZStep]
      cases a.shape <;> rfl)
    (Event.mk.injEq .. |>.mpr ⟨H5.pc,H5.sp,rfl,rfl⟩) rfl rfl
  obtain ⟨f,walk,post⟩ := loop he ha a.size _ _ he.current he.current rfl _ H6
      (by simp (config := {decide := true}) only [s6, s5, s4, s3, s2, s1, getPc, getPS, getNext, getPutSame, getPutOther, target, payload, index] <;> rfl)
      (by simp (config := {decide := true}) only [s6, s5, s4, s3, s2, s1, getPc, getPS, getNext, getPutSame, getPutOther, target, payload, index] <;> rfl)
      (by simp (config := {decide := true}) only [s6, s5, s4, s3, s2, s1, getPc, getPS, getNext, getPutSame, getPutOther, target, payload, index] <;> rfl)
      (by simp (config := {decide := true}) only [s6, s5, s4, s3, s2, s1, getPc, getPS, getNext, getPutSame, getPutOther, target, payload, index] <;> rfl)
      (by simp (config := {decide := true}) only [s6, s5, s4, s3, s2, s1, getPc, getPS, getNext, getPutSame, getPutOther, target, payload, index] <;> rfl)
  exact ⟨f,step0 _ _ (step1 _ _ (step2 _ _ (step3 _ _ (step4 _ _ (step5 _ _ (walk)))))),post⟩

structure Safe (e : Env) (a : Args) (l : List Event) (fuel : Nat) : Prop where
  sp : ∀ ev ∈ l, ev.low = e.state.sp
  silent : calls e l = []
  accesses : ∀ x ∈ l.flatMap Event.accesses,
    (∃ d, d+8 ≤ 16 ∧ x = ⟨true,addr (a.out+d),8⟩) ∨
      (∃ d, d+8 ≤ a.extent ∧ x = ⟨false,addr (a.store+d),8⟩) ∨
      (∃ d, d+8 ≤ 16 ∧ x = ⟨false,addr (a.node+d),8⟩) ∨
      (∃ d, d+8 ≤ 8 ∧ x = ⟨false,addr (a.slot+d),8⟩)
  steps : l.length ≤ fuel

private theorem Safe.add {e : Env} {a : Args} {l : List Event} {fuel : Nat}
    (h : Safe e a l fuel) (i : Nat) (xs : List DataAccess)
    (ok : ∀ x ∈ xs, (∃ d, d+8 ≤ 16 ∧ x = ⟨true,addr (a.out+d),8⟩) ∨
      (∃ d, d+8 ≤ a.extent ∧ x = ⟨false,addr (a.store+d),8⟩) ∨
      (∃ d, d+8 ≤ 16 ∧ x = ⟨false,addr (a.node+d),8⟩) ∨
      (∃ d, d+8 ≤ 8 ∧ x = ⟨false,addr (a.slot+d),8⟩)) :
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
    (h : Safe e a l fuel) (i d : Nat) (ok : d+8 ≤ 16) :
    Safe e a (writeLog e i (a.out+d) :: l) (fuel+1) :=
  h.add i _ (fun _ hx => Or.inl ⟨d,ok,List.mem_singleton.mp hx⟩)

private theorem Safe.store {e : Env} {a : Args} {l : List Event} {fuel : Nat}
    (h : Safe e a l fuel) (i d : Nat) (ok : d+8 ≤ a.extent) :
    Safe e a (readLog e i (a.store+d) :: l) (fuel+1) :=
  h.add i _ (fun _ hx => Or.inr (Or.inl ⟨d,ok,List.mem_singleton.mp hx⟩))

private theorem Safe.node {e : Env} {a : Args} {l : List Event} {fuel : Nat}
    (h : Safe e a l fuel) (i d : Nat) (ok : d+8 ≤ 16) :
    Safe e a (readLog e i (a.node+d) :: l) (fuel+1) :=
  h.add i _ (fun _ hx => Or.inr (Or.inr (Or.inl ⟨d,ok,List.mem_singleton.mp hx⟩)))

private theorem Safe.slot {e : Env} {a : Args} {l : List Event} {fuel : Nat}
    (h : Safe e a l fuel) (i d : Nat) (ok : d+8 ≤ 8) :
    Safe e a (readLog e i (a.slot+d) :: l) (fuel+1) :=
  h.add i _ (fun _ hx => Or.inr (Or.inr (Or.inr ⟨d,ok,List.mem_singleton.mp hx⟩)))

private theorem Safe.raise {e : Env} {a : Args} {l : List Event} {u v : Nat}
    (h : Safe e a l u) (le : u ≤ v) : Safe e a l v :=
  ⟨h.sp,h.silent,h.accesses,Nat.le_trans h.steps le⟩

private theorem safe (e : Env) (m : Lantern.Reference.Memory) (a : Args) (he : Entry m a)
    (fuel i : Nat) (live : i < a.size) :
    Safe e a (walkLog e m a fuel i) (8*fuel+4) := by
  have nil : Safe e a [] 0 := ⟨by simp,rfl,by simp,by simp⟩
  have hit : Safe e a (finishLog e a) 4 :=
    ((((nil.skip 19).skip 18).out 17 8 (by decide)).out 16 0 (by decide))
  have missEnd : Safe e a (missLog e) 2 := (nil.skip 15).skip 14
  induction fuel generalizing i with
  | zero => rw [walkLog]; exact nil.raise (by omega)
  | succ fuel ih =>
    have fit := bounds he live
    have tail : Safe e a (if parent m a i = missing then missLog e
        else walkLog e m a fuel (parent m a i)) (8*fuel+4) := by
      split
      · exact missEnd.raise (by omega)
      next h => exact ih _ (Nat.lt_trans ((he.order i live).resolve_left h) live)
    rw [walkLog]
    split
    · simp only [row,Nat.add_assoc]
      exact ((((hit.skip 9).skip 8).store 7 (offset a i+64) (by omega)).skip 6).raise (by omega)
    unfold walkLogRest
    split
    · simp only [row,Nat.add_assoc]
      exact ((((((((tail.skip 13).skip 12).store 11 (offset a i+80) (by omega)).store 10 (offset a i+256) (by omega)).skip 9).skip 8).store 7 (offset a i+64) (by omega)).skip 6).raise (by omega)
    · simp only [row,Nat.add_assoc]
      exact ((((((((tail.skip 13).skip 12).store 11 (offset a i+80) (by omega)).skip 10).skip 9).skip 8).store 7 (offset a i+64) (by omega)).skip 6).raise (by omega)

theorem safety (e : Env) (m : Lantern.Reference.Memory) (a : Args) (he : Entry m a) :
    Safe e a (footprint e m a) (stepBound m a) := by
  have fit := bounds he he.current
  unfold offset start at fit
  have tail := safe e m a he a.size _ he.current
  unfold stepBound
  exact ((((((tail.skip 5).slot 4 0 (by omega)).node 3 0 (by omega)).node 2 8 (by omega)).skip 1).store 0 264 (by omega)).raise (by omega)

private theorem access {e : Env} {m : Lantern.Reference.Memory} {a : Args} (he : Entry m a)
    {l : List Event} (hs : Safe e a l (stepBound m a))
    (w : Bool) (q : Lantern.Reference.Address) (h : q ∈ dataBytes e w l) :
    if w then contract.writable m a q else contract.readable m a q := by
  obtain ⟨x,hx,hq⟩ := List.mem_flatMap.mp (List.mem_filter.mp h).1
  obtain ⟨hx,hw⟩ := List.mem_filter.mp hx
  rw [← beq_iff_eq.mp hw]
  obtain ⟨j,hj,rfl⟩ := List.mem_map.mp hq
  rcases hs.accesses _ hx with ⟨d,hd,rfl⟩ | ⟨d,hd,rfl⟩ | ⟨d,hd,rfl⟩ | ⟨d,hd,rfl⟩
  · exact addr_within_sub he.outFits hd (List.mem_range.mp hj)
  · exact Or.inl (addr_within_sub he.storeFit hd (List.mem_range.mp hj))
  · exact Or.inr (Or.inl (addr_within_sub he.nodeFit hd (List.mem_range.mp hj)))
  · exact Or.inr (Or.inr (addr_within_sub he.slotFit hd (List.mem_range.mp hj)))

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


theorem pathByWords {e₁ e₂ : Env} {m₁ m₂ : Lantern.Reference.Memory} {a : Args}
    (he : Entry m₁ a) (hb : e₁.base = e₂.base) (hs : e₁.state.sp = e₂.state.sp)
    (st : ∀ d, d+8 ≤ a.extent → u64At m₁ (a.store+d) = u64At m₂ (a.store+d))
    (tgt : target m₁ a = target m₂ a) (idx : index m₁ a = index m₂ a) :
    footprint e₁ m₁ a = footprint e₂ m₂ a := by
  have aux (fuel i : Nat) (live : i < a.size) :
      walkLog e₁ m₁ a fuel i = walkLog e₂ m₂ a fuel i := by
    induction fuel generalizing i with
    | zero => rfl
    | succ fuel ih =>
      have fit := bounds he live
      have hgt : height m₁ a i = height m₂ a i := by
        unfold height row
        rw [Nat.add_assoc]
        exact st _ (by omega)
      have par : parent m₁ a i = parent m₂ a i := by
        unfold parent row
        rw [Nat.add_assoc]
        exact st _ (by omega)
      by_cases lost : parent m₁ a i = missing
      · simp only [walkLog,walkLogRest,← par,hgt,tgt,ite_eq_left lost,missLog,finishLog,readLog,writeLog,quiet,pcAt,hb,hs]
      have step := ih _ (Nat.lt_trans ((he.order i live).resolve_left lost) live)
      simp only [walkLog,walkLogRest,← par,hgt,tgt,ite_eq_right lost,step,missLog,finishLog,readLog,writeLog,quiet,pcAt,hb,hs]
  have first := aux a.size _ he.current
  simp only [footprint,← idx,first,missLog,finishLog,readLog,writeLog,quiet,pcAt,hb,hs]

private theorem sameLog {e₁ e₂ : Env} {m₁ m₂ : Lantern.Reference.Memory} {a : Args}
    (he : Entry m₁ a) (hp : SamePublic e₁ e₂)
    (hm : ∀ p, contract.readable m₁ a p → ¬contract.secret m₁ a p → m₁ p = m₂ p) :
    footprint e₁ m₁ a = footprint e₂ m₂ a := by
  have st (d : Nat) (hd : d+8 ≤ a.extent) :
      u64At m₁ (a.store+d) = u64At m₂ (a.store+d) := by
    apply GetMaxPayloadGasLimit.u64At_congr
    intro j hj
    apply hm _ _ (fun h => h)
    rw [show addr (a.store+d+j) = addr (a.store+d) + addr j from BitVec.ofNat_add ..]
    exact Or.inl (addr_within_sub he.storeFit hd hj)
  have nd (d : Nat) (hd : d+8 ≤ 16) :
      u64At m₁ (a.node+d) = u64At m₂ (a.node+d) := by
    apply GetMaxPayloadGasLimit.u64At_congr
    intro j hj
    apply hm _ _ (fun h => h)
    rw [show addr (a.node+d+j) = addr (a.node+d) + addr j from BitVec.ofNat_add ..]
    exact Or.inr (Or.inl (addr_within_sub he.nodeFit hd hj))
  have sl (d : Nat) (hd : d+8 ≤ 8) :
      u64At m₁ (a.slot+d) = u64At m₂ (a.slot+d) := by
    apply GetMaxPayloadGasLimit.u64At_congr
    intro j hj
    apply hm _ _ (fun h => h)
    rw [show addr (a.slot+d+j) = addr (a.slot+d) + addr j from BitVec.ofNat_add ..]
    exact Or.inr (Or.inr (addr_within_sub he.slotFit hd hj))
  have tgt : target m₁ a = target m₂ a := sl 0 (by decide)
  have idx : index m₁ a = index m₂ a := nd 0 (by decide)
  exact pathByWords he hp.1 hp.2.2.2.2.2.1 st tgt idx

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

abbrev ControlTrace := Lantern.Reference.Ancestor.ControlTrace machine controlExecution

theorem controlTrace : ControlTrace := by
  intro e₁ e₂ m₁ m₂ a f₁ f₂ pcs₁ pcs₂ he₁ he₂ ha₁ ha₂ hp hm ex₁ ex₂
  obtain ⟨_, hw₁, _⟩ := execution e₁ m₁ a he₁ ha₁
  obtain ⟨_, hw₂, _⟩ := execution e₂ m₂ a he₂ ha₂
  obtain ⟨t₁, hx₁, rfl⟩ := ex₁
  obtain ⟨t₂, hx₂, rfl⟩ := ex₂
  rw [(DWalk.unique hx₁ hw₁).2, (DWalk.unique hx₂ hw₂).2]
  exact congrArg (List.map Event.pc) (sameLog he₁ hp hm)

private def sampleArgs : Args := ⟨.minimal, .gloas, 0x2000038, 0x2010000, 0x2020000, 0x2100000, 2552, 1⟩
private def sampleBase : Lantern.Reference.Address := 0x37b040
private def sampleProg : Program := .ofWords sampleBase (words .minimalG).toList
private def sampleData (p : Lantern.Reference.Address) : BitVec 8 :=
  if p.toNat = 0x2000038 then 248 else
  if p.toNat = 0x2000039 then 9 else
  if p.toNat = 0x2000140 then 176 else
  if p.toNat = 0x2000141 then 8 else
  if p.toNat = 0x2000148 then 1 else
  if p.toNat = 0x2000150 then 248 else
  if p.toNat = 0x2000151 then 9 else
  if 0x2000938 ≤ p.toNat ∧ p.toNat < 0x2000940 then 255 else 0
private def sampleMem : Arm64.Memory := {
  cells := fun p => if sampleBase.toNat ≤ p.toNat ∧ p.toNat < sampleBase.toNat + 80 then
    some (some Perm.rx, (sampleProg).code[(p - sampleBase).toNat]!)
    else some (some Perm.rw, sampleData p)
}
private def sampleEnv : Env := {
  state := {
    pc := sampleBase
    sp := 0x3000000
    regs := (((RegFile.empty.write 0 (addr sampleArgs.store)).write 1 (addr sampleArgs.node)).write 2 (addr sampleArgs.slot)).write 3 (addr sampleArgs.out)
    mem := (sampleMem)
    status := .Running
  }
  prog := (sampleProg)
  base := sampleBase
  textBytes := 80
  calleeName := fun _ => ""
  mkEvent := event
  stackBytes := 0
  entryOffset := 0
}

private theorem sampleLoaded : (sampleProg).CodeLoaded (sampleMem) := by
  unfold Program.CodeLoaded
  refine ⟨by decide, by decide, ?_⟩
  intro i hi
  change i < 80 at hi
  have hp : (sampleBase + addr i).toNat = 0x37b040 + i := by
    rw [BitVec.toNat_add, BitVec.toNat_ofNat, show sampleBase.toNat = 0x37b040 from rfl,
      Nat.mod_eq_of_lt (by omega : i < 2 ^ 64), Nat.mod_eq_of_lt (by omega)]
  have hi' : (sampleBase + addr i - sampleBase).toNat = i := by
    rw [show sampleBase + addr i - sampleBase = addr i by bv_omega]
    rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]
  have hc : (sampleMem).cells (sampleBase + addr i) = some (some Perm.rx, (sampleProg).code[i]) := by
    simp only [sampleMem, hp, show sampleBase.toNat = 0x37b040 from rfl, hi']
    rw [ite_eq_left (by omega : 0x37b040 ≤ 0x37b040 + i ∧ 0x37b040 + i < 0x37b040 + 80),
      getElem!_pos (sampleProg).code i hi]
  change (sampleMem).read8 (sampleBase + addr i) = _ ∧ (sampleMem).perm (sampleBase + addr i) = some Perm.rx ∧
    (sampleMem).isLazyFree (sampleBase + addr i) = false
  simp [Arm64.Memory.read8, Arm64.Memory.perm, Arm64.Memory.isLazyFree, hc] <;> exact ⟨rfl, rfl⟩

private theorem samplePerm (q : Lantern.Reference.Address) (hq : 0x37b040 + 80 ≤ q.toNat) :
    (sampleMem).canRead q 1 = true ∧ (sampleMem).canWrite q 1 = true := by
  have hc : (sampleMem).cells q = some (some Perm.rw, sampleData q) := by
    change (if 0x37b040 ≤ q.toNat ∧ q.toNat < 0x37b040 + 80 then _ else _) = _
    rw [ite_eq_right (by omega : ¬(0x37b040 ≤ q.toNat ∧ q.toNat < 0x37b040 + 80))]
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
      | (intro i hi; change i < 1 at hi; have h : i = 0 := (by omega); subst i; decide +kernel)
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
      change 0x2100000 ≤ q.toNat ∧ q.toNat < 0x2100000 + 16 at hq
      change 0x37b040 ≤ q.toNat ∧ q.toNat < 0x37b040 + 80 at h
      omega
    · intro q hq
      change 0x3000000 - 0 ≤ q.toNat ∧ q.toNat < 0x3000000 at hq
      omega
    · intro q hq
      change (0x2000038 ≤ q.toNat ∧ q.toNat < 0x2000038 + 2552) ∨
        (0x2010000 ≤ q.toNat ∧ q.toNat < 0x2010000 + 16) ∨
        (0x2020000 ≤ q.toNat ∧ q.toNat < 0x2020000 + 8) at hq
      exact ((samplePerm) q (by omega)).1
    · intro q hq
      change 0x2100000 ≤ q.toNat ∧ q.toNat < 0x2100000 + 16 at hq
      exact (samplePerm) q (by omega)


end Lantern.ARM64.Ancestor
