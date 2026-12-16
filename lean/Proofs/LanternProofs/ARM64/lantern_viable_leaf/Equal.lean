import LanternProofs.ARM64.lantern_seen_size.TailOps
import LanternProofs.ARM64.lantern_store_size.Execution
import LanternReference.GetMaxPayloadGasLimit
import LanternProofs.ViableLeaf
import LanternModels.ARM64.lantern_viable_leafImage
import LanternProofs.ARM64.lantern_app_store_slot.Loop

namespace Lantern.Proofs.ARM64.lantern_viable_leaf

open Arm64 Lantern.Contract Lantern.Models Lantern.Models.ARM64
open Lantern.Reference Lantern.Reference.ViableLeaf
open Lantern.Proofs.ARM64.Contract Lantern.Proofs.ARM64.Helpers Lantern.Proofs.ARM64.Helpers.Mem
open Lantern.Proofs.ARM64.lantern_app_store_slot
  (r get put load movZ regOp retInst event loadStep movZStep immOp subResult cmpStep subC subZ addRegStep subRegStep retStep
    getPutSame getPutOther getNext getPc pcAt advancePcAt pcForward)

set_option linter.unusedSimpArgs false
set_option maxHeartbeats 2400000
set_option maxRecDepth 6144

private abbrev contract := spec


abbrev stepBound (_m : Lantern.Reference.Memory) (a : Args) := 8*a.size+55

def words (p : Shape) := match p with
  | .mainnet => lantern_viable_leaf.words0
  | .mainnetG => lantern_viable_leaf.words0
  | .minimal => lantern_viable_leaf.words1
  | .minimalG => lantern_viable_leaf.words1

private abbrev field (dst base : Nat) (off : BitVec 64) : Instr :=
  .ldr .W64 .X64 false (r dst) (.Offset (r base) off)

private abbrev nodeAddr : Instr := .dataProc3 .W64 .MADD (r 5) (r 1) (r 8) (r 4)
private abbrev publish (src : Nat) (off : BitVec 64) : Instr := .str .X64 (r src) (.Offset (r 3) off)
private abbrev testLast : Instr := .addSubImm .W64 .ADDS .xzr (r 1) 1 false


private def amount (p : Shape) : Nat := if p.bytes = 576 then 5 else 3

private abbrev scale (p : Shape) : Instr :=
  .bitfield .W64 .UBFM (r 10) (r 9) (64 - amount p) (63 - amount p)
private abbrev limit (p : Shape) : Instr := .bitfield .W64 .UBFM (r 9) (r 9) (64 - amount p) 63
private abbrev branch : Instr := .cbz .W64 true (r 9) 56
private abbrev xorWord (j : Nat) : Instr := .logicalShift .W64 .EOR (r j) (r j) (r 6) .LSL 0
private abbrev mergeWord : Instr := .logicalShift .W64 .ORR (r 4) (r 4) (r 7) .LSL 0
private abbrev compareZero : Instr := .addSubImm .W64 .SUBS .xzr (r 4) 0 false
private abbrev setFlag : Instr := .condSelect .W64 .CSINC (r 4) .xzr .xzr .NE

private abbrev blockScale (p : Shape) : Instr := .bitfield .W64 .UBFM (r 6) (r 6) (amount p) 63
private abbrev pickSource : Instr := .condSelect .W64 .CSEL (r 7) (r 9) (r 7) .HI
private abbrev pickFlag : Instr := .condSelect .W64 .CSEL (r 4) (r 11) (r 4) .EQ
private abbrev joinFlag : Instr := .logicalShift .W64 .AND (r 4) (r 4) (r 11) .LSL 0
private abbrev boundAdd : Instr := .addSubImm .W64 .ADDS (r 7) (r 7) 2 false
private abbrev slotAddr : Instr := .addSubImm .W64 .ADD (r 2) (r 0) 64 false

def instrs (p : Shape) : Array Instr :=
  #[field 12 2 0,field 5 1 0,field 4 0 264,regOp .ADD (r 4) (r 0) (r 4),
    movZ 8 (BitVec.ofNat 16 p.bytes),.dataProc3 .W64 .MADD (r 5) (r 5) (r 8) (r 4),
    field 6 5 64,blockScale p,field 7 5 88,field 9 5 128,regOp .SUBS .xzr (r 12) (r 6),
    pickSource,movZ 11 1,field 6 0 24,.cbz .W64 false (r 6) 32,
    regOp .SUBS .xzr (r 7) (r 6),.bCond .EQ 24,boundAdd,.bCond .CS 88,
    regOp .SUBS .xzr (r 7) (r 12),.bCond .CS 8,movZ 11 0,slotAddr,
    field 9 2 0,scale p,limit p,branch,field 4 0 264,regOp .ADD (r 4) (r 0) (r 4),
    field 1 1 0,movZ 8 (BitVec.ofNat 16 p.bytes),nodeAddr,field 6 5 64,
    regOp .SUBS .xzr (r 6) (r 10),.bCond .LS 32,field 1 5 80,testLast,.bCond .NE (-24),
    movZ 0 33,retInst,movZ 0 4,retInst,field 4 5 0,field 6 2 8,xorWord 4,
    field 7 5 8,field 6 2 16,xorWord 7,mergeWord,field 7 5 16,field 6 2 24,xorWord 7,
    mergeWord,field 7 5 24,field 6 2 32,xorWord 7,mergeWord,compareZero,setFlag,
    field 6 2 0,.addSubImm .W64 .SUBS .xzr (r 6) 0 false,pickFlag,joinFlag,
    publish 4 0,movZ 0 0,retInst]

theorem decoded (p : Shape) (i : Fin 66) : decode (words p)[i.val]! = some (instrs p)[i.val]! := by
  cases p <;> decide +revert

def program (e : Env) (p : Shape) : Program := .ofWords e.base (words p).toList

structure Image (e : Env) (p : Shape) : Prop where
  offset : e.entryOffset = 0
  size : e.textBytes = 264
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
    (placed : e.prog.CodeLoaded s.mem) {i : Fin 66} (pc : s.pc = pcAt e i.val) :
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
  have hsize : e.prog.code.length = 264 := by
    rw [h.prog, program, ofWords_code_length]
    cases p <;> decide
  have hbase : e.prog.base = e.base := by rw [h.prog, program]; rfl
  have hout : ¬Within out 8 (e.prog.base + addr i) := fun hw => by
    apply apart _ hw
    rw [hbase, hsize] at hfit
    have hi' : i < 264 := hsize ▸ hi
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

private theorem one {e : Env} {s t : State} {ev : Event} {i : Fin 66}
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
    (hi : i < 66) (op : (instrs a.shape)[i]! = field dst base (addr off))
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
    (hi : i < 66) (op : Instr) (hw : (instrs a.shape)[i]! = op)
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
    (k src off p n : Nat) (small : k < 66) (pc : b.pc = pcAt e k)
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


private theorem err33 {e : Env} {a : Args} {m : Lantern.Reference.Memory}
    (he : Entry m a) (ha : admitted e m a) (b : State) (h : Ready e a 38 b)
    (noneEq : ref m a = (33,none)) : Runs e m a b [quiet e 38, quiet e 39] := by
  have pc := h.pc
  have loaded : e.prog.CodeLoaded b.mem := h.mem.symm ▸ ha.2.loaded
  let d := (put b 0 33).advancePC
  let f := d.setPC (ret e)
  have pd : d.pc = pcAt e 39 := advancePcAt (s := put b 0 33) pc
  have saved (k : Nat) (lo : 18 ≤ k) (up : k ≤ 30) : get d k = get e.state k := by
    have same : get b k = get b k := rfl
    simp only [d,getNext,getPutOther _ _ _ _ (apartReg lo up (by decide : 0 < 18)),same]
    exact h.saved k lo up
  have last : e.prog.evalInst retInst d = f := by
    rw [retStep,saved 30 (by decide) (by decide)]
    rfl
  have fetched := fetch (s := d) (i := ⟨39,by decide⟩) ha.1 loaded pd
  change _ = some retInst at fetched
  have done := DWalk.last (s := d) (prog := e.prog) (mkEv := e.mkEvent) h.running
    fetched (by rfl) (by rw [last]; exact h.running)
  have obs : e.mkEvent retInst d = quiet e 39 := by
    rw [ha.1.mkEvent]
    exact Event.mk.injEq .. |>.mpr ⟨pd,h.sp,rfl,rfl⟩
  rw [last,obs] at done

  have third : Fragment e b d (quiet e 38) :=
    one (s := b) (i := ⟨38,by decide⟩) ha.1 loaded h.running pc rfl rfl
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
    rw [mem];exact postError he noneEq

private theorem err4 {e : Env} {a : Args} {m : Lantern.Reference.Memory}
    (he : Entry m a) (ha : admitted e m a) (b : State) (h : Ready e a 40 b)
    (noneEq : ref m a = (4,none)) : Runs e m a b [quiet e 40, quiet e 41] := by
  have pc := h.pc
  have loaded : e.prog.CodeLoaded b.mem := h.mem.symm ▸ ha.2.loaded
  let d := (put b 0 4).advancePC
  let f := d.setPC (ret e)
  have pd : d.pc = pcAt e 41 := advancePcAt (s := put b 0 4) pc
  have saved (k : Nat) (lo : 18 ≤ k) (up : k ≤ 30) : get d k = get e.state k := by
    have same : get b k = get b k := rfl
    simp only [d,getNext,getPutOther _ _ _ _ (apartReg lo up (by decide : 0 < 18)),same]
    exact h.saved k lo up
  have last : e.prog.evalInst retInst d = f := by
    rw [retStep,saved 30 (by decide) (by decide)]
    rfl
  have fetched := fetch (s := d) (i := ⟨41,by decide⟩) ha.1 loaded pd
  change _ = some retInst at fetched
  have done := DWalk.last (s := d) (prog := e.prog) (mkEv := e.mkEvent) h.running
    fetched (by rfl) (by rw [last]; exact h.running)
  have obs : e.mkEvent retInst d = quiet e 41 := by
    rw [ha.1.mkEvent]
    exact Event.mk.injEq .. |>.mpr ⟨pd,h.sp,rfl,rfl⟩
  rw [last,obs] at done

  have third : Fragment e b d (quiet e 40) :=
    one (s := b) (i := ⟨40,by decide⟩) ha.1 loaded h.running pc rfl rfl
      (movZStep e.prog b 0 4) (Event.mk.injEq .. |>.mpr ⟨pc,h.sp,rfl,rfl⟩)
  refine ⟨f,third _ _ done,⟨⟨⟨rfl,h.sp,?_,?_⟩,h.fp⟩,h.running,?_,?_⟩,?_⟩
  · intro j lo up
    exact saved j (by omega) (by omega)
  · exact saved 18 (by decide) (by decide)
  · change ∀ x, b.mem.perm x = e.state.mem.perm x; rw [h.mem]; exact fun _ => rfl
  · change ∀ x, e.state.mem.isLazyFree x = false → b.mem.isLazyFree x = false
    rw [h.mem]; exact fun _ hx => hx
  · simp only [f,d,getPc,getNext,getPutSame _ 0 _ (by decide)]
    have mem : b.mem.read8 = m := by rw [h.mem];exact funext ha.2.memory
    change Post m a 4 b.mem.read8
    rw [mem];exact postError he noneEq


private theorem amountEq (a : Args) : amount a.shape = ComputeStartSlotAtEpoch.log2SlotsPerEpoch a.preset := by
  unfold amount
  rw [shapeBytes]
  cases a.preset <;> rfl

private theorem scaleStep (p : Program) (s : State) (k : Shape) :
    p.evalInst (scale k) s = (put s 10 (get s 9 <<< amount k)).advancePC := by
  cases k <;> rfl

private theorem limitStep (p : Program) (s : State) (k : Shape) :
    p.evalInst (limit k) s = (put s 9 (get s 9 >>> (64 - amount k))).advancePC := by
  cases k <;> rfl

private theorem branchStep (p : Program) (s : State) :
    p.evalInst branch s =
      if get s 9 ≠ 0 then s.setPC (s.pc + 56) else s.advancePC := by
  simp [Program.evalInst, execInstWithSvc, State.readReg, beq_iff_eq, ne_eq]

private theorem xorStep (p : Program) (s : State) (j : Nat) :
    p.evalInst (xorWord j) s = (put s j (get s j ^^^ get s 6)).advancePC := by
  simp [Program.evalInst, execInstWithSvc, shiftVal, shift64, evalLogical, State.readReg, State.writeReg,
    xorWord]

private theorem mergeStep (p : Program) (s : State) :
    p.evalInst mergeWord s = (put s 4 (get s 4 ||| get s 7)).advancePC := by
  simp [Program.evalInst, execInstWithSvc, shiftVal, shift64, evalLogical, State.readReg, State.writeReg,
    mergeWord]

private theorem flagStep (p : Program) (s : State) :
    p.evalInst setFlag ((s.setPState (AddWithCarry64 (get s 4) (~~~0) true).2).advancePC) =
      (put (s.setPState (AddWithCarry64 (get s 4) (~~~0) true).2).advancePC 4
        (if get s 4 = 0 then 1 else 0)).advancePC := by
  change (put _ 4 (if ConditionHolds .NE (AddWithCarry64 (get s 4) (~~~0) true).2 then 0 else 1)).advancePC = _
  have h : ConditionHolds .NE (AddWithCarry64 (get s 4) (~~~0) true).2 = !(decide (get s 4 = 0)) := by
    rw [← condEQ]
    rfl
  rw [h]
  split <;> simp_all


def finishLog (e : Env) (a : Args) (i : Nat) : List Event :=
  [readLog e 42 (row a i),readLog e 43 (a.slot+8),quiet e 44,
    readLog e 45 (row a i+8),readLog e 46 (a.slot+16),quiet e 47,quiet e 48,
    readLog e 49 (row a i+16),readLog e 50 (a.slot+24),quiet e 51,quiet e 52,
    readLog e 53 (row a i+24),readLog e 54 (a.slot+32),quiet e 55,quiet e 56,
    quiet e 57,quiet e 58,readLog e 59 a.slot,quiet e 60,quiet e 61,quiet e 62,
    writeLog e 63 a.out,quiet e 64,quiet e 65]

private theorem publishFlag {e : Env} {a : Args} {m : Lantern.Reference.Memory}
    (he : Entry m a) (ha : admitted e m a) (b : State) (h : Ready e a 63 b)
    (i : Nat) (val : get b 4 = addr (matchesRoot m a i))
    (hit : ref m a = (0,some (matchesRoot m a i))) :
    Runs e m a b [writeLog e 63 a.out,quiet e 64,quiet e 65] := by
  have loaded : e.prog.CodeLoaded b.mem := h.mem.symm ▸ ha.2.loaded
  have perm (q) (w : Writable a q) : b.mem.canWrite q 1 = true := by
    rw [h.mem]; exact (ha.2.writePerm q w).2
  obtain ⟨st1,loaded2,w⟩ := emit ha loaded h.running h.sp 63 4 0 a.out (matchesRoot m a i)
    (by decide) h.pc rfl ((BitVec.add_zero _).trans h.out) val
    (by have := flagBound m a i; omega) he.outFits perm (fun _ w => w)
  let c := (b.setMem (b.mem.write64 (addr a.out) (addr (matchesRoot m a i)))).advancePC
  have pc : c.pc = pcAt e 64 := advancePcAt (s := b.setMem _) h.pc
  let d := (put c 0 0).advancePC
  let f := d.setPC (ret e)
  have pd : d.pc = pcAt e 65 := advancePcAt (s := put c 0 0) pc
  have saved (k : Nat) (lo : 18 ≤ k) (up : k ≤ 30) : get d k = get e.state k := by
    have same : get c k = get b k := rfl
    simp only [d,getNext,getPutOther _ _ _ _ (apartReg lo up (by decide : 0 < 18)),same]
    exact h.saved k lo up
  have last : e.prog.evalInst retInst d = f := by
    rw [retStep,saved 30 (by decide) (by decide)]
    rfl
  have fetched := fetch (s := d) (i := ⟨65,by decide⟩) ha.1 loaded2 pd
  change _ = some retInst at fetched
  have done := DWalk.last (s := d) (prog := e.prog) (mkEv := e.mkEvent) h.running
    fetched (by rfl) (by rw [last]; exact h.running)
  have obs : e.mkEvent retInst d = quiet e 65 := by
    rw [ha.1.mkEvent]
    exact Event.mk.injEq .. |>.mpr ⟨pd,h.sp,rfl,rfl⟩
  rw [last,obs] at done

  have third : Fragment e c d (quiet e 64) :=
    one (s := c) (i := ⟨64,by decide⟩) ha.1 loaded2 h.running pc rfl rfl
      (movZStep e.prog c 0 0) (Event.mk.injEq .. |>.mpr ⟨pc,h.sp,rfl,rfl⟩)
  refine ⟨f,st1 _ _ (third _ _ done),⟨⟨⟨rfl,h.sp,?_,?_⟩,h.fp⟩,h.running,?_,?_⟩,?_⟩
  · intro j lo up
    exact saved j (by omega) (by omega)
  · exact saved 18 (by decide) (by decide)
  · intro x
    change (b.mem.write64 (addr a.out) (addr (matchesRoot m a i))).perm x = _
    rw [perm_write64,h.mem]
  · intro x hx
    change (b.mem.write64 (addr a.out) (addr (matchesRoot m a i))).isLazyFree x = _
    rw [h.mem]
    exact isLazyFree_write64_false _ _ _ _ hx
  · simp only [f,d,getPc,getNext,getPutSame _ 0 _ (by decide)]
    have mem : b.mem.read8 = m := by rw [h.mem];exact funext ha.2.memory
    rw [mem] at w
    exact postHit he hit w


private theorem joinStep (p : Program) (s : State) :
    p.evalInst joinFlag s = (put s 4 (get s 4 &&& get s 11)).advancePC := by
  simp [Program.evalInst, execInstWithSvc, shiftVal, shift64, evalLogical, State.readReg, State.writeReg,
    joinFlag]

private theorem finish {e : Env} {a : Args} {m : Lantern.Reference.Memory}
    (he : Entry m a) (ha : admitted e m a) (s42 : State) (H42 : Ready e a 42 s42)
    (i : Nat) (live : i < a.size) (ptr : get s42 5 = addr (row a i)) (cp : get s42 2 = addr a.slot) (jg : get s42 11 = addr (gate m a))
    (hit : ref m a = (0,some (matchesRoot m a i))) : Runs e m a s42 (finishLog e a i) := by
  have fit := bounds he live
  obtain ⟨s43,eq42⟩ : ∃ s, s = (put s42 4 (addr (u64At m (row a i+0)))).advancePC := ⟨_,rfl⟩
  obtain ⟨step42,H43⟩ := readStep ha (s := s42) H42 4 5 0 (row a i+0)
    (by decide) (by decide) rfl (by rw [ptr,← BitVec.ofNat_add])
    (fun _ hj => by rw [row,Nat.add_assoc];exact Or.inl (addr_within_sub he.storeFit (by omega : (offset a i+0)+8 ≤ a.extent) hj))
  rw [← eq42] at step42 H43
  have v43_4 : get s43 4 = addr (u64At m (row a i+0)) := by rw [eq42,getNext,getPutSame _ _ _ (by decide)]
  have v43_5 : get s43 5 = addr (row a i) := by rw [eq42,getNext,getPutOther _ _ _ _ (by decide),ptr]
  have v43_2 : get s43 2 = addr a.slot := by rw [eq42,getNext,getPutOther _ _ _ _ (by decide),cp]
  obtain ⟨s44,eq43⟩ : ∃ s, s = (put s43 6 (addr (u64At m (a.slot+8)))).advancePC := ⟨_,rfl⟩
  obtain ⟨step43,H44⟩ := readStep ha (s := s43) H43 6 2 8 (a.slot+8)
    (by decide) (by decide) rfl (by rw [v43_2,← BitVec.ofNat_add])
    (fun _ hj => Or.inr (Or.inr (Or.inl (addr_within_sub he.slotFit (by decide : 8+8 ≤ 40) hj))))
  rw [← eq43] at step43 H44
  have v44_6 : get s44 6 = addr (u64At m (a.slot+8)) := by rw [eq43,getNext,getPutSame _ _ _ (by decide)]
  have v44_4 : get s44 4 = addr (u64At m (row a i+0)) := by rw [eq43,getNext,getPutOther _ _ _ _ (by decide),v43_4]
  have v44_5 : get s44 5 = addr (row a i) := by rw [eq43,getNext,getPutOther _ _ _ _ (by decide),v43_5]
  have v44_2 : get s44 2 = addr a.slot := by rw [eq43,getNext,getPutOther _ _ _ _ (by decide),v43_2]
  obtain ⟨s45,eq44⟩ : ∃ s, s = (put s44 4 (diff m a i 0)).advancePC := ⟨_,rfl⟩
  obtain ⟨step44,H45⟩ := logicalStep ha (s := s44) H44 4 (diff m a i 0)
    (by decide) (by decide) (xorWord 4) rfl (by rw [xorStep,v44_4,v44_6];rfl)
    (Event.mk.injEq .. |>.mpr ⟨H44.pc,H44.sp,rfl,rfl⟩) rfl rfl
  rw [← eq44] at step44 H45
  have v45_4 : get s45 4 = diff m a i 0 := by rw [eq44,getNext,getPutSame _ _ _ (by decide)]
  have v45_5 : get s45 5 = addr (row a i) := by rw [eq44,getNext,getPutOther _ _ _ _ (by decide),v44_5]
  have v45_2 : get s45 2 = addr a.slot := by rw [eq44,getNext,getPutOther _ _ _ _ (by decide),v44_2]
  obtain ⟨s46,eq45⟩ : ∃ s, s = (put s45 7 (addr (u64At m (row a i+8)))).advancePC := ⟨_,rfl⟩
  obtain ⟨step45,H46⟩ := readStep ha (s := s45) H45 7 5 8 (row a i+8)
    (by decide) (by decide) rfl (by rw [v45_5,← BitVec.ofNat_add])
    (fun _ hj => by rw [row,Nat.add_assoc];exact Or.inl (addr_within_sub he.storeFit (by omega : (offset a i+8)+8 ≤ a.extent) hj))
  rw [← eq45] at step45 H46
  have v46_7 : get s46 7 = addr (u64At m (row a i+8)) := by rw [eq45,getNext,getPutSame _ _ _ (by decide)]
  have v46_4 : get s46 4 = diff m a i 0 := by rw [eq45,getNext,getPutOther _ _ _ _ (by decide),v45_4]
  have v46_5 : get s46 5 = addr (row a i) := by rw [eq45,getNext,getPutOther _ _ _ _ (by decide),v45_5]
  have v46_2 : get s46 2 = addr a.slot := by rw [eq45,getNext,getPutOther _ _ _ _ (by decide),v45_2]
  obtain ⟨s47,eq46⟩ : ∃ s, s = (put s46 6 (addr (u64At m (a.slot+16)))).advancePC := ⟨_,rfl⟩
  obtain ⟨step46,H47⟩ := readStep ha (s := s46) H46 6 2 16 (a.slot+16)
    (by decide) (by decide) rfl (by rw [v46_2,← BitVec.ofNat_add])
    (fun _ hj => Or.inr (Or.inr (Or.inl (addr_within_sub he.slotFit (by decide : 16+8 ≤ 40) hj))))
  rw [← eq46] at step46 H47
  have v47_6 : get s47 6 = addr (u64At m (a.slot+16)) := by rw [eq46,getNext,getPutSame _ _ _ (by decide)]
  have v47_4 : get s47 4 = diff m a i 0 := by rw [eq46,getNext,getPutOther _ _ _ _ (by decide),v46_4]
  have v47_7 : get s47 7 = addr (u64At m (row a i+8)) := by rw [eq46,getNext,getPutOther _ _ _ _ (by decide),v46_7]
  have v47_5 : get s47 5 = addr (row a i) := by rw [eq46,getNext,getPutOther _ _ _ _ (by decide),v46_5]
  have v47_2 : get s47 2 = addr a.slot := by rw [eq46,getNext,getPutOther _ _ _ _ (by decide),v46_2]
  obtain ⟨s48,eq47⟩ : ∃ s, s = (put s47 7 (diff m a i 8)).advancePC := ⟨_,rfl⟩
  obtain ⟨step47,H48⟩ := logicalStep ha (s := s47) H47 7 (diff m a i 8)
    (by decide) (by decide) (xorWord 7) rfl (by rw [xorStep,v47_7,v47_6];rfl)
    (Event.mk.injEq .. |>.mpr ⟨H47.pc,H47.sp,rfl,rfl⟩) rfl rfl
  rw [← eq47] at step47 H48
  have v48_7 : get s48 7 = diff m a i 8 := by rw [eq47,getNext,getPutSame _ _ _ (by decide)]
  have v48_4 : get s48 4 = diff m a i 0 := by rw [eq47,getNext,getPutOther _ _ _ _ (by decide),v47_4]
  have v48_5 : get s48 5 = addr (row a i) := by rw [eq47,getNext,getPutOther _ _ _ _ (by decide),v47_5]
  have v48_2 : get s48 2 = addr a.slot := by rw [eq47,getNext,getPutOther _ _ _ _ (by decide),v47_2]
  obtain ⟨s49,eq48⟩ : ∃ s, s = (put s48 4 ((diff m a i 0 ||| diff m a i 8))).advancePC := ⟨_,rfl⟩
  obtain ⟨step48,H49⟩ := logicalStep ha (s := s48) H48 4 ((diff m a i 0 ||| diff m a i 8))
    (by decide) (by decide) (mergeWord) rfl (by rw [mergeStep,v48_4,v48_7])
    (Event.mk.injEq .. |>.mpr ⟨H48.pc,H48.sp,rfl,rfl⟩) rfl rfl
  rw [← eq48] at step48 H49
  have v49_4 : get s49 4 = (diff m a i 0 ||| diff m a i 8) := by rw [eq48,getNext,getPutSame _ _ _ (by decide)]
  have v49_5 : get s49 5 = addr (row a i) := by rw [eq48,getNext,getPutOther _ _ _ _ (by decide),v48_5]
  have v49_2 : get s49 2 = addr a.slot := by rw [eq48,getNext,getPutOther _ _ _ _ (by decide),v48_2]
  obtain ⟨s50,eq49⟩ : ∃ s, s = (put s49 7 (addr (u64At m (row a i+16)))).advancePC := ⟨_,rfl⟩
  obtain ⟨step49,H50⟩ := readStep ha (s := s49) H49 7 5 16 (row a i+16)
    (by decide) (by decide) rfl (by rw [v49_5,← BitVec.ofNat_add])
    (fun _ hj => by rw [row,Nat.add_assoc];exact Or.inl (addr_within_sub he.storeFit (by omega : (offset a i+16)+8 ≤ a.extent) hj))
  rw [← eq49] at step49 H50
  have v50_7 : get s50 7 = addr (u64At m (row a i+16)) := by rw [eq49,getNext,getPutSame _ _ _ (by decide)]
  have v50_4 : get s50 4 = (diff m a i 0 ||| diff m a i 8) := by rw [eq49,getNext,getPutOther _ _ _ _ (by decide),v49_4]
  have v50_5 : get s50 5 = addr (row a i) := by rw [eq49,getNext,getPutOther _ _ _ _ (by decide),v49_5]
  have v50_2 : get s50 2 = addr a.slot := by rw [eq49,getNext,getPutOther _ _ _ _ (by decide),v49_2]
  obtain ⟨s51,eq50⟩ : ∃ s, s = (put s50 6 (addr (u64At m (a.slot+24)))).advancePC := ⟨_,rfl⟩
  obtain ⟨step50,H51⟩ := readStep ha (s := s50) H50 6 2 24 (a.slot+24)
    (by decide) (by decide) rfl (by rw [v50_2,← BitVec.ofNat_add])
    (fun _ hj => Or.inr (Or.inr (Or.inl (addr_within_sub he.slotFit (by decide : 24+8 ≤ 40) hj))))
  rw [← eq50] at step50 H51
  have v51_6 : get s51 6 = addr (u64At m (a.slot+24)) := by rw [eq50,getNext,getPutSame _ _ _ (by decide)]
  have v51_4 : get s51 4 = (diff m a i 0 ||| diff m a i 8) := by rw [eq50,getNext,getPutOther _ _ _ _ (by decide),v50_4]
  have v51_7 : get s51 7 = addr (u64At m (row a i+16)) := by rw [eq50,getNext,getPutOther _ _ _ _ (by decide),v50_7]
  have v51_5 : get s51 5 = addr (row a i) := by rw [eq50,getNext,getPutOther _ _ _ _ (by decide),v50_5]
  have v51_2 : get s51 2 = addr a.slot := by rw [eq50,getNext,getPutOther _ _ _ _ (by decide),v50_2]
  obtain ⟨s52,eq51⟩ : ∃ s, s = (put s51 7 (diff m a i 16)).advancePC := ⟨_,rfl⟩
  obtain ⟨step51,H52⟩ := logicalStep ha (s := s51) H51 7 (diff m a i 16)
    (by decide) (by decide) (xorWord 7) rfl (by rw [xorStep,v51_7,v51_6];rfl)
    (Event.mk.injEq .. |>.mpr ⟨H51.pc,H51.sp,rfl,rfl⟩) rfl rfl
  rw [← eq51] at step51 H52
  have v52_7 : get s52 7 = diff m a i 16 := by rw [eq51,getNext,getPutSame _ _ _ (by decide)]
  have v52_4 : get s52 4 = (diff m a i 0 ||| diff m a i 8) := by rw [eq51,getNext,getPutOther _ _ _ _ (by decide),v51_4]
  have v52_5 : get s52 5 = addr (row a i) := by rw [eq51,getNext,getPutOther _ _ _ _ (by decide),v51_5]
  have v52_2 : get s52 2 = addr a.slot := by rw [eq51,getNext,getPutOther _ _ _ _ (by decide),v51_2]
  obtain ⟨s53,eq52⟩ : ∃ s, s = (put s52 4 (((diff m a i 0 ||| diff m a i 8) ||| diff m a i 16))).advancePC := ⟨_,rfl⟩
  obtain ⟨step52,H53⟩ := logicalStep ha (s := s52) H52 4 (((diff m a i 0 ||| diff m a i 8) ||| diff m a i 16))
    (by decide) (by decide) (mergeWord) rfl (by rw [mergeStep,v52_4,v52_7])
    (Event.mk.injEq .. |>.mpr ⟨H52.pc,H52.sp,rfl,rfl⟩) rfl rfl
  rw [← eq52] at step52 H53
  have v53_4 : get s53 4 = ((diff m a i 0 ||| diff m a i 8) ||| diff m a i 16) := by rw [eq52,getNext,getPutSame _ _ _ (by decide)]
  have v53_5 : get s53 5 = addr (row a i) := by rw [eq52,getNext,getPutOther _ _ _ _ (by decide),v52_5]
  have v53_2 : get s53 2 = addr a.slot := by rw [eq52,getNext,getPutOther _ _ _ _ (by decide),v52_2]
  obtain ⟨s54,eq53⟩ : ∃ s, s = (put s53 7 (addr (u64At m (row a i+24)))).advancePC := ⟨_,rfl⟩
  obtain ⟨step53,H54⟩ := readStep ha (s := s53) H53 7 5 24 (row a i+24)
    (by decide) (by decide) rfl (by rw [v53_5,← BitVec.ofNat_add])
    (fun _ hj => by rw [row,Nat.add_assoc];exact Or.inl (addr_within_sub he.storeFit (by omega : (offset a i+24)+8 ≤ a.extent) hj))
  rw [← eq53] at step53 H54
  have v54_7 : get s54 7 = addr (u64At m (row a i+24)) := by rw [eq53,getNext,getPutSame _ _ _ (by decide)]
  have v54_4 : get s54 4 = ((diff m a i 0 ||| diff m a i 8) ||| diff m a i 16) := by rw [eq53,getNext,getPutOther _ _ _ _ (by decide),v53_4]
  have v54_2 : get s54 2 = addr a.slot := by rw [eq53,getNext,getPutOther _ _ _ _ (by decide),v53_2]
  obtain ⟨s55,eq54⟩ : ∃ s, s = (put s54 6 (addr (u64At m (a.slot+32)))).advancePC := ⟨_,rfl⟩
  obtain ⟨step54,H55⟩ := readStep ha (s := s54) H54 6 2 32 (a.slot+32)
    (by decide) (by decide) rfl (by rw [v54_2,← BitVec.ofNat_add])
    (fun _ hj => Or.inr (Or.inr (Or.inl (addr_within_sub he.slotFit (by decide : 32+8 ≤ 40) hj))))
  rw [← eq54] at step54 H55
  have v55_6 : get s55 6 = addr (u64At m (a.slot+32)) := by rw [eq54,getNext,getPutSame _ _ _ (by decide)]
  have v55_4 : get s55 4 = ((diff m a i 0 ||| diff m a i 8) ||| diff m a i 16) := by rw [eq54,getNext,getPutOther _ _ _ _ (by decide),v54_4]
  have v55_7 : get s55 7 = addr (u64At m (row a i+24)) := by rw [eq54,getNext,getPutOther _ _ _ _ (by decide),v54_7]
  obtain ⟨s56,eq55⟩ : ∃ s, s = (put s55 7 (diff m a i 24)).advancePC := ⟨_,rfl⟩
  obtain ⟨step55,H56⟩ := logicalStep ha (s := s55) H55 7 (diff m a i 24)
    (by decide) (by decide) (xorWord 7) rfl (by rw [xorStep,v55_7,v55_6];rfl)
    (Event.mk.injEq .. |>.mpr ⟨H55.pc,H55.sp,rfl,rfl⟩) rfl rfl
  rw [← eq55] at step55 H56
  have v56_7 : get s56 7 = diff m a i 24 := by rw [eq55,getNext,getPutSame _ _ _ (by decide)]
  have v56_4 : get s56 4 = ((diff m a i 0 ||| diff m a i 8) ||| diff m a i 16) := by rw [eq55,getNext,getPutOther _ _ _ _ (by decide),v55_4]
  obtain ⟨s57,eq56⟩ : ∃ s, s = (put s56 4 ((((diff m a i 0 ||| diff m a i 8) ||| diff m a i 16) ||| diff m a i 24))).advancePC := ⟨_,rfl⟩
  obtain ⟨step56,H57⟩ := logicalStep ha (s := s56) H56 4 ((((diff m a i 0 ||| diff m a i 8) ||| diff m a i 16) ||| diff m a i 24))
    (by decide) (by decide) (mergeWord) rfl (by rw [mergeStep,v56_4,v56_7])
    (Event.mk.injEq .. |>.mpr ⟨H56.pc,H56.sp,rfl,rfl⟩) rfl rfl
  rw [← eq56] at step56 H57
  have v57_4 : get s57 4 = (((diff m a i 0 ||| diff m a i 8) ||| diff m a i 16) ||| diff m a i 24) := by rw [eq56,getNext,getPutSame _ _ _ (by decide)]

  let s58 := (s57.setPState (AddWithCarry64 (get s57 4) (~~~0) true).2).advancePC
  have step57 : Fragment e s57 s58 (quiet e 57) :=
    one (s := s57) (i := ⟨57,by decide⟩) ha.1 (H57.mem.symm ▸ ha.2.loaded) H57.running H57.pc
      rfl rfl rfl (Event.mk.injEq .. |>.mpr ⟨H57.pc,H57.sp,rfl,rfl⟩)
  have H58 : Ready e a 58 s58 := H57.flags _
  have check : e.prog.evalInst setFlag s58 = (put s58 4 (addr (CheckpointIs.matchesRoot m a i))).advancePC := by
    have h : get s57 4 = mask m a i := v57_4
    exact (flagStep e.prog s57).trans (congrArg (fun x => (put s58 4 x).advancePC)
      (by rw [h]; exact flag m a i))
  obtain ⟨step58,H59⟩ := logicalStep ha (s := s58) H58 4 (addr (CheckpointIs.matchesRoot m a i))
    (by decide) (by decide) setFlag rfl check (Event.mk.injEq .. |>.mpr ⟨H58.pc,H58.sp,rfl,rfl⟩) rfl rfl
  let s59 := (put s58 4 (addr (CheckpointIs.matchesRoot m a i))).advancePC
  have k11_42 := jg
  have k11_43 : get s43 11 = addr (gate m a) := by simp (config := {decide := true}) only [eq42,getNext,getPutOther,k11_42]
  have k11_44 : get s44 11 = addr (gate m a) := by simp (config := {decide := true}) only [eq43,getNext,getPutOther,k11_43]
  have k11_45 : get s45 11 = addr (gate m a) := by simp (config := {decide := true}) only [eq44,getNext,getPutOther,k11_44]
  have k11_46 : get s46 11 = addr (gate m a) := by simp (config := {decide := true}) only [eq45,getNext,getPutOther,k11_45]
  have k11_47 : get s47 11 = addr (gate m a) := by simp (config := {decide := true}) only [eq46,getNext,getPutOther,k11_46]
  have k11_48 : get s48 11 = addr (gate m a) := by simp (config := {decide := true}) only [eq47,getNext,getPutOther,k11_47]
  have k11_49 : get s49 11 = addr (gate m a) := by simp (config := {decide := true}) only [eq48,getNext,getPutOther,k11_48]
  have k11_50 : get s50 11 = addr (gate m a) := by simp (config := {decide := true}) only [eq49,getNext,getPutOther,k11_49]
  have k11_51 : get s51 11 = addr (gate m a) := by simp (config := {decide := true}) only [eq50,getNext,getPutOther,k11_50]
  have k11_52 : get s52 11 = addr (gate m a) := by simp (config := {decide := true}) only [eq51,getNext,getPutOther,k11_51]
  have k11_53 : get s53 11 = addr (gate m a) := by simp (config := {decide := true}) only [eq52,getNext,getPutOther,k11_52]
  have k11_54 : get s54 11 = addr (gate m a) := by simp (config := {decide := true}) only [eq53,getNext,getPutOther,k11_53]
  have k11_55 : get s55 11 = addr (gate m a) := by simp (config := {decide := true}) only [eq54,getNext,getPutOther,k11_54]
  have k11_56 : get s56 11 = addr (gate m a) := by simp (config := {decide := true}) only [eq55,getNext,getPutOther,k11_55]
  have k11_57 : get s57 11 = addr (gate m a) := by simp (config := {decide := true}) only [eq56,getNext,getPutOther,k11_56]
  have k11_58 : get s58 11 = addr (gate m a) := by simp (config := {decide := true}) only [s58,getNext,getPS,k11_57]
  have k11_59 : get s59 11 = addr (gate m a) := by simp (config := {decide := true}) only [s59,getNext,getPutOther,k11_58]
  have k2_42 := cp
  have k2_43 : get s43 2 = addr (a.slot) := by simp (config := {decide := true}) only [eq42,getNext,getPutOther,k2_42]
  have k2_44 : get s44 2 = addr (a.slot) := by simp (config := {decide := true}) only [eq43,getNext,getPutOther,k2_43]
  have k2_45 : get s45 2 = addr (a.slot) := by simp (config := {decide := true}) only [eq44,getNext,getPutOther,k2_44]
  have k2_46 : get s46 2 = addr (a.slot) := by simp (config := {decide := true}) only [eq45,getNext,getPutOther,k2_45]
  have k2_47 : get s47 2 = addr (a.slot) := by simp (config := {decide := true}) only [eq46,getNext,getPutOther,k2_46]
  have k2_48 : get s48 2 = addr (a.slot) := by simp (config := {decide := true}) only [eq47,getNext,getPutOther,k2_47]
  have k2_49 : get s49 2 = addr (a.slot) := by simp (config := {decide := true}) only [eq48,getNext,getPutOther,k2_48]
  have k2_50 : get s50 2 = addr (a.slot) := by simp (config := {decide := true}) only [eq49,getNext,getPutOther,k2_49]
  have k2_51 : get s51 2 = addr (a.slot) := by simp (config := {decide := true}) only [eq50,getNext,getPutOther,k2_50]
  have k2_52 : get s52 2 = addr (a.slot) := by simp (config := {decide := true}) only [eq51,getNext,getPutOther,k2_51]
  have k2_53 : get s53 2 = addr (a.slot) := by simp (config := {decide := true}) only [eq52,getNext,getPutOther,k2_52]
  have k2_54 : get s54 2 = addr (a.slot) := by simp (config := {decide := true}) only [eq53,getNext,getPutOther,k2_53]
  have k2_55 : get s55 2 = addr (a.slot) := by simp (config := {decide := true}) only [eq54,getNext,getPutOther,k2_54]
  have k2_56 : get s56 2 = addr (a.slot) := by simp (config := {decide := true}) only [eq55,getNext,getPutOther,k2_55]
  have k2_57 : get s57 2 = addr (a.slot) := by simp (config := {decide := true}) only [eq56,getNext,getPutOther,k2_56]
  have k2_58 : get s58 2 = addr (a.slot) := by simp (config := {decide := true}) only [s58,getNext,getPS,k2_57]
  have k2_59 : get s59 2 = addr (a.slot) := by simp (config := {decide := true}) only [s59,getNext,getPutOther,k2_58]
  let s60 := (put s59 6 (addr (target m a))).advancePC
  obtain ⟨step59,H60⟩ := readStep ha (s := s59) H59 6 2 0 a.slot (by decide) (by decide) rfl
    ((BitVec.add_zero _).trans k2_59)
    (fun _ hj => Or.inr (Or.inr (Or.inl (addr_within_sub he.slotFit (by decide : 0+8 ≤ 40) hj))))
  let s61 := (s60.setPState (AddWithCarry64 (addr (target m a)) (~~~0) true).2).advancePC
  have step60 : Fragment e s60 s61 (quiet e 60) :=
    one (s := s60) (i := ⟨60,by decide⟩) ha.1 (H60.mem.symm ▸ ha.2.loaded) H60.running H60.pc
      rfl rfl rfl (Event.mk.injEq .. |>.mpr ⟨H60.pc,H60.sp,rfl,rfl⟩)
  have H61 : Ready e a 61 s61 := H60.flags _
  have h11 : get s61 11 = addr (gate m a) := by
    simp (config := {decide := true}) only [s61,s60,getNext,getPS,getPutOther,k11_59]
  have h4 : get s61 4 = addr (CheckpointIs.matchesRoot m a i) := by
    simp (config := {decide := true}) only [s61,s60,s59,getNext,getPS,getPutOther,getPutSame]
  have z : addr (target m a) = 0 ↔ target m a = 0 := by
    rw [← BitVec.toNat_inj,wordNat (show target m a < 2^64 from SeenSize.u64At_lt ..)];rfl
  let s62 := (put s61 4 (if target m a = 0 then addr (gate m a) else addr (CheckpointIs.matchesRoot m a i))).advancePC
  obtain ⟨step61,H62⟩ := logicalStep ha (s := s61) H61 4 (if target m a = 0 then addr (gate m a) else addr (CheckpointIs.matchesRoot m a i))
    (by decide) (by decide) (pickFlag) rfl (by
      change (put s61 4 (if ConditionHolds .EQ (AddWithCarry64 (addr (target m a)) (~~~0) true).2 then get s61 11 else get s61 4)).advancePC = _
      simp only [condEQ,decide_eq_true_eq,z,h11,h4])
    (Event.mk.injEq .. |>.mpr ⟨H61.pc,H61.sp,rfl,rfl⟩) rfl rfl
  let s63 := (put s62 4 (addr (matchesRoot m a i))).advancePC
  obtain ⟨step62,H63⟩ := logicalStep ha (s := s62) H62 4 (addr (matchesRoot m a i))
    (by decide) (by decide) (joinFlag) rfl (by
      rw [joinStep]; simp (config := {decide := true}) only [s62, getNext, getPutSame, getPutOther, getPc, getPS, h11, andFlag] <;> rfl)
    (Event.mk.injEq .. |>.mpr ⟨H62.pc,H62.sp,rfl,rfl⟩) rfl rfl
  obtain ⟨f,walk,post⟩ := publishFlag he ha _ H63 i (by rw [getNext,getPutSame _ _ _ (by decide)]) hit
  exact ⟨f,step42 _ _ (step43 _ _ (step44 _ _ (step45 _ _ (step46 _ _ (step47 _ _ (step48 _ _ (step49 _ _ (step50 _ _ (step51 _ _ (step52 _ _ (step53 _ _ (step54 _ _ (step55 _ _ (step56 _ _ (step57 _ _ (step58 _ _ (step59 _ _ (step60 _ _ (step61 _ _ (step62 _ _ (walk))))))))))))))))))))),post⟩


def missLog (e : Env) := [quiet e 38, quiet e 39]

def walkLogRest (e : Env) (m : Lantern.Reference.Memory) (a : Args) (i : Nat) (tail : List Event) :=
  readLog e 35 (row a i+80) :: quiet e 36 :: quiet e 37 ::
      (if parent m a i = missing then missLog e else tail)

def walkLog (e : Env) (m : Lantern.Reference.Memory) (a : Args) : Nat → Nat → List Event
  | 0, _ => []
  | fuel+1, i => quiet e 31 :: readLog e 32 (row a i+64) :: quiet e 33 ::
      quiet e 34 :: (if height m a i ≤ scaled m a then finishLog e a i
      else walkLogRest e m a i (walkLog e m a fuel (parent m a i)))

def tailLog (e : Env) (m : Lantern.Reference.Memory) (a : Args) :=
  readLog e 23 a.slot :: quiet e 24 :: quiet e 25 :: quiet e 26 ::
    (if high m a ≠ 0 then [quiet e 40,quiet e 41] else
     readLog e 27 (a.store+264) :: quiet e 28 :: readLog e 29 a.node :: quiet e 30 ::
       walkLog e m a a.size (index m a))

private theorem word (m : Lantern.Reference.Memory) (p : Nat) :
    (addr (u64At m p)).toNat = u64At m p := Nat.mod_eq_of_lt (SeenSize.u64At_lt ..)

private theorem parentEq (m : Lantern.Reference.Memory) (a : Args) (i : Nat) :
    addr (parent m a i) = -1#64 ↔ parent m a i = missing := by
  rw [← BitVec.toNat_inj,parent,word]
  rfl

private theorem rowAddr (a : Args) (i : Nat) :
    addr (a.store + start) + addr i * addr a.shape.bytes = addr (row a i) := by
  rw [shapeBytes,← BitVec.ofNat_mul,← BitVec.ofNat_add,row,offset,Nat.add_assoc]



private def Chain (e : Env) (m : Lantern.Reference.Memory) (a : Args) (fuel i : Nat) :=
  ∀ s, Ready e a 31 s →
    get s 1 = addr i → get s 2 = addr a.slot → get s 10 = addr (scaled m a) →
    get s 4 = addr (a.store+start) → get s 8 = addr a.shape.bytes → get s 11 = addr (gate m a) →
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
    (go : parent m a i ≠ missing → Chain e m a fuel (parent m a i))
    (bad : parent m a i = missing → ref m a = (33,none))
    (s35 : State) (H35 : Ready e a 35 s35) (ptr : get s35 5 = addr (row a i))
    (slot : get s35 10 = addr (scaled m a)) (base : get s35 4 = addr (a.store+start))
    (strideReg : get s35 8 = addr a.shape.bytes)
    (status : get s35 2 = addr a.slot) (jg : get s35 11 = addr (gate m a)) :
    Runs e m a s35 (walkLogRest e m a i (walkLog e m a fuel (parent m a i))) := by
  have fit := bounds he live
  unfold walkLogRest
  let s36 := (put s35 1 (addr (u64At m (row a i+80)))).advancePC
  obtain ⟨step35,H36⟩ := readStep ha (s := s35) H35 1 5 80 (row a i+80)
    (by decide) (by decide) rfl (by rw [ptr,← BitVec.ofNat_add])
    (fun _ hj => by rw [row,Nat.add_assoc];exact Or.inl (addr_within_sub he.storeFit (by omega : (offset a i+80)+8 ≤ a.extent) hj))
  let s37 := (s36.setPState (AddWithCarry64 (addr (parent m a i)) 1#64 false).2).advancePC
  have step36 : Fragment e s36 s37 (quiet e 36) :=
    one (s := s36) (i := ⟨36,by decide⟩) ha.1 (H36.mem.symm ▸ ha.2.loaded) H36.running H36.pc
      rfl rfl (by
        change e.prog.evalInst testLast s36 = _
        rw [testLastStep]
        simp (config := {decide := true}) only [s36, getPc, getPS, getNext, getPutSame, getPutOther, s37, parent])
      (Event.mk.injEq .. |>.mpr ⟨H36.pc,H36.sp,rfl,rfl⟩)
  have H37 : Ready e a 37 s37 := H36.flags _
  have step37 : Fragment e s37 (e.prog.evalInst (.bCond .NE (-24)) s37) (quiet e 37) :=
    one (s := s37) (i := ⟨37,by decide⟩) ha.1 (H37.mem.symm ▸ ha.2.loaded) H37.running H37.pc
      rfl rfl rfl (Event.mk.injEq .. |>.mpr ⟨H37.pc,H37.sp,rfl,rfl⟩)
  have br : e.prog.evalInst (.bCond .NE (-24)) s37 =
      if parent m a i ≠ missing then s37.setPC (s37.pc+(-24)) else s37.advancePC := by
    change (if ConditionHolds .NE (AddWithCarry64 (addr (parent m a i)) 1#64 false).2 then
      s37.setPC (s37.pc+(-24)) else s37.advancePC) = _
    simp only [isPresent,decide_eq_true_eq,ne_eq,parentEq]
  rw [br] at step37
  by_cases lost : parent m a i = missing
  case pos =>
    rw [ite_eq_right (fun h => h lost)] at step37
    simp only [ite_eq_left lost]
    obtain ⟨f,walk,post⟩ := err33 he ha _ H37.follow (bad lost)
    exact ⟨f,step35 _ _ (step36 _ _ (step37 _ _ (walk))),post⟩

  rw [ite_eq_left lost] at step37
  simp only [ite_eq_right lost]
  have H31 : Ready e a 31 (s37.setPC (s37.pc+(-24))) := H37.jump (-24) (by decide)
  obtain ⟨f,walk,post⟩ := go lost _ H31
      (by simp (config := {decide := true}) only [s37, s36, getPc, getPS, getNext, getPutSame, getPutOther, slot, base, strideReg, status, parent] <;> rfl)
      (by simp (config := {decide := true}) only [s37, s36, getPc, getPS, getNext, getPutSame, getPutOther, slot, base, strideReg, status, parent] <;> rfl)
      (by simp (config := {decide := true}) only [s37, s36, getPc, getPS, getNext, getPutSame, getPutOther, slot, base, strideReg, status, parent] <;> rfl)
      (by simp (config := {decide := true}) only [s37, s36, getPc, getPS, getNext, getPutSame, getPutOther, slot, base, strideReg, status, parent] <;> rfl)
      (by simp (config := {decide := true}) only [s37, s36, getPc, getPS, getNext, getPutSame, getPutOther, slot, base, strideReg, status, parent] <;> rfl)
      (by simp (config := {decide := true}) only [s37, s36, getNext, getPutSame, getPutOther, getPc, getPS, jg] <;> rfl)
  exact ⟨f,step35 _ _ (step36 _ _ (step37 _ _ (walk))),post⟩

private theorem inspect {e : Env} {m : Lantern.Reference.Memory} {a : Args}
    (ok : high m a = 0 ∧ eligible m a ≠ none) (he : Entry m a) (ha : admitted e m a) (fuel i : Nat) (live : i < a.size)
    (correct : answer m a = walk m a (fuel+1) i)
    (go : ¬ height m a i ≤ scaled m a → parent m a i ≠ missing →
      Chain e m a fuel (parent m a i)) : Chain e m a (fuel+1) i := by
  intro s31 H31 idx status slot base strideReg jg
  have fit := bounds he live
  rw [walk] at correct
  rw [walkLog]
  let s32 := (put s31 5 (addr (row a i))).advancePC
  obtain ⟨step31,H32⟩ := logicalStep ha (s := s31) H31 5 (addr (row a i))
    (by decide) (by decide) (nodeAddr) rfl (by
      change (put s31 5 (get s31 4 + get s31 1 * get s31 8)).advancePC = _
      rw [base,idx,strideReg,rowAddr])
    (Event.mk.injEq .. |>.mpr ⟨H31.pc,H31.sp,rfl,rfl⟩) rfl rfl
  let s33 := (put s32 6 (addr (u64At m (row a i+64)))).advancePC
  obtain ⟨step32,H33⟩ := readStep ha (s := s32) H32 6 5 64 (row a i+64)
    (by decide) (by decide) rfl (by simp (config := {decide := true}) only [s32, getPc, getPS, getNext, getPutSame, getPutOther, ← BitVec.ofNat_add])
    (fun _ hj => by rw [row,Nat.add_assoc];exact Or.inl (addr_within_sub he.storeFit (by omega : (offset a i+64)+8 ≤ a.extent) hj))
  let s34 := (s33.setPState (AddWithCarry64 (addr (height m a i)) (~~~(addr (scaled m a))) true).2).advancePC
  have step33 : Fragment e s33 s34 (quiet e 33) :=
    one (s := s33) (i := ⟨33,by decide⟩) ha.1 (H33.mem.symm ▸ ha.2.loaded) H33.running H33.pc
      rfl rfl (by
        change e.prog.evalInst (regOp .SUBS .xzr (r 6) (r 10)) s33 = _
        rw [cmpStep]
        simp (config := {decide := true}) only [s33, s32, getPc, getPS, getNext, getPutSame, getPutOther, s34, height, slot])
      (Event.mk.injEq .. |>.mpr ⟨H33.pc,H33.sp,rfl,rfl⟩)
  have H34 : Ready e a 34 s34 := H33.flags _
  have step34 : Fragment e s34 (e.prog.evalInst (.bCond .LS 32) s34) (quiet e 34) :=
    one (s := s34) (i := ⟨34,by decide⟩) ha.1 (H34.mem.symm ▸ ha.2.loaded) H34.running H34.pc
      rfl rfl rfl (Event.mk.injEq .. |>.mpr ⟨H34.pc,H34.sp,rfl,rfl⟩)
  have br : e.prog.evalInst (.bCond .LS 32) s34 =
      if height m a i ≤ scaled m a then s34.setPC (s34.pc+32) else s34.advancePC := by
    change (if ConditionHolds .LS (AddWithCarry64 (addr (height m a i)) (~~~(addr (scaled m a))) true).2 then
      s34.setPC (s34.pc+32) else s34.advancePC) = _
    simp only [condLS,decide_eq_true_eq,height,word,BitVec.toNat_ofNat,Nat.mod_eq_of_lt (CheckpointBlock.lowLt ok.1),Nat.mod_eq_of_lt (SeenSize.u64At_lt ..)] <;> rfl
  rw [br] at step34
  by_cases stop : height m a i ≤ scaled m a
  case pos =>
    rw [ite_eq_left stop] at step34
    simp only [ite_eq_left stop] at correct ⊢
    have H42 : Ready e a 42 (s34.setPC (s34.pc+32)) := H34.jump 32 (by decide)
    obtain ⟨f,walk,post⟩ := finish he ha _ H42 i live
      (by simp (config := {decide := true}) only [s34, s33, s32, getPc, getPS, getNext, getPutSame, getPutOther, idx, status] <;> rfl)
      (by simp (config := {decide := true}) only [s34, s33, s32, getPc, getPS, getNext, getPutSame, getPutOther, idx, status] <;> rfl)
      (by simp (config := {decide := true}) only [s34, s33, s32, getNext, getPutSame, getPutOther, getPc, getPS, jg] <;> rfl) (by rw [success ok,correct])
    exact ⟨f,step31 _ _ (step32 _ _ (step33 _ _ (step34 _ _ (walk)))),post⟩

  rw [ite_eq_right stop] at step34
  simp only [ite_eq_right stop] at correct ⊢
  obtain ⟨f,walk,post⟩ := descend he ha fuel i live (go stop)
    (fun h => by rw [success ok,correct,ite_eq_left h]) _ H34.follow
      (by simp (config := {decide := true}) only [s34, s33, s32, getPc, getPS, getNext, getPutSame, getPutOther, base, slot, strideReg, status] <;> rfl)
      (by simp (config := {decide := true}) only [s34, s33, s32, getPc, getPS, getNext, getPutSame, getPutOther, base, slot, strideReg, status] <;> rfl)
      (by simp (config := {decide := true}) only [s34, s33, s32, getPc, getPS, getNext, getPutSame, getPutOther, base, slot, strideReg, status] <;> rfl)
      (by simp (config := {decide := true}) only [s34, s33, s32, getPc, getPS, getNext, getPutSame, getPutOther, base, slot, strideReg, status] <;> rfl)
      (by simp (config := {decide := true}) only [s34,s33,s32,getPc,getPS,getNext,getPutSame,getPutOther,status])
      (by simp (config := {decide := true}) only [s34, s33, s32, getNext, getPutSame, getPutOther, getPc, getPS, jg] <;> rfl)
  exact ⟨f,step31 _ _ (step32 _ _ (step33 _ _ (step34 _ _ (walk)))),post⟩

private theorem loop {e : Env} {m : Lantern.Reference.Memory} {a : Args}
    (ok : high m a = 0 ∧ eligible m a ≠ none) (he : Entry m a) (ha : admitted e m a) (fuel i : Nat) (live : i < a.size) (enough : i < fuel)
    (correct : answer m a = walk m a fuel i) :
    Chain e m a fuel i := by
  induction fuel generalizing i with
  | zero => omega
  | succ fuel ih =>
    apply inspect ok he ha fuel i live correct
    intro stop present
    have lt := (he.order i live).resolve_left present
    exact ih (parent m a i) (by omega) (by omega)
      (by rw [correct,walk,ite_eq_right stop,ite_eq_right present])

private theorem enter (e : Env) (m : Lantern.Reference.Memory) (a : Args)
    (he : Entry m a) (ha : admitted e m a) (good : eligible m a ≠ none)
    (s23 : State) (H23 : Ready e a 23 s23)
    (node : get s23 1 = addr a.node) (slot : get s23 2 = addr a.slot)
    (jg : get s23 11 = addr (gate m a)) :
    Runs e m a s23 (tailLog e m a) := by
  have fit := bounds he he.current
  unfold offset start at fit

  let s24 := (put s23 9 (addr (target m a))).advancePC
  obtain ⟨step23,H24⟩ := readStep ha (s := s23) H23 9 2 0 a.slot (by decide) (by decide) rfl
    ((BitVec.add_zero _).trans slot)
    (fun _ hj => Or.inr (Or.inr (Or.inl (addr_within_sub he.slotFit (by decide : 0+8 ≤ 40) hj))))
  let s25 := (put s24 10 (addr (scaled m a))).advancePC
  obtain ⟨step24,H25⟩ := logicalStep ha (s := s24) H24 10 (addr (scaled m a))
    (by decide) (by decide) (scale a.shape) rfl (by
      rw [scaleStep,amountEq]
      have eq : get s24 9 = addr (target m a) := by rw [getNext,getPutSame _ _ _ (by decide)]
      rw [eq,CheckpointBlock.scaled]
      apply congrArg (fun v => (put s24 10 v).advancePC)
      apply BitVec.eq_of_toNat_eq
      simp only [BitVec.toNat_shiftLeft,BitVec.toNat_ofNat,target,Nat.mod_eq_of_lt (SeenSize.u64At_lt m a.slot)])
    (Event.mk.injEq .. |>.mpr ⟨H24.pc,H24.sp,rfl,rfl⟩) rfl rfl
  let s26 := (put s25 9 (addr (high m a))).advancePC
  have hi : high m a < 2^64 := Nat.lt_of_le_of_lt (Nat.shiftRight_le ..) (SeenSize.u64At_lt m a.slot)
  obtain ⟨step25,H26⟩ := logicalStep ha (s := s25) H25 9 (addr (high m a))
    (by decide) (by decide) (limit a.shape) rfl (by
      rw [limitStep,amountEq]
      have eq : get s25 9 = addr (target m a) := by
        simp (config := {decide := true}) only [s25,s24,getNext,getPutOther,getPutSame]
      have bits : addr (target m a) >>> ComputeStartSlotAtEpoch.shiftLimit a.preset = addr (high m a) := by
        rw [← BitVec.toNat_inj,BitVec.toNat_ushiftRight,BitVec.toNat_ofNat,BitVec.toNat_ofNat,
          Nat.mod_eq_of_lt hi, target, Nat.mod_eq_of_lt (SeenSize.u64At_lt m a.slot)]
        rfl
      rw [eq]; exact congrArg (fun v => (put s25 9 v).advancePC) bits)
    (Event.mk.injEq .. |>.mpr ⟨H25.pc,H25.sp,rfl,rfl⟩) rfl rfl
  have step26 : Fragment e s26 (e.prog.evalInst branch s26) (quiet e 26) :=
    one (s := s26) (i := ⟨26,by decide⟩) ha.1 (H26.mem.symm ▸ ha.2.loaded) H26.running H26.pc
      rfl rfl rfl (Event.mk.injEq .. |>.mpr ⟨H26.pc,H26.sp,rfl,rfl⟩)
  have eq : get s26 9 = 0 ↔ high m a = 0 := by
    simp (config := {decide := true}) only [s26,getNext,getPutSame]
    rw [← BitVec.toNat_inj,BitVec.toNat_ofNat,Nat.mod_eq_of_lt hi]; rfl
  rw [branchStep] at step26
  unfold tailLog
  by_cases ok : high m a = 0
  case neg =>
    rw [ite_eq_left (mt eq.mp ok)] at step26
    rw [ite_eq_left ok]
    obtain ⟨f,done,post⟩ := err4 he ha _ (H26.jump 56 (by decide)) (overflow ok)
    exact ⟨f,step23 _ _ (step24 _ _ (step25 _ _ (step26 _ _ done))),post⟩
  rw [ite_eq_right (fun h => h (eq.mpr ok))] at step26
  rw [ite_eq_right (fun h => h ok)]
  let s27 := s26.advancePC
  have H27 : Ready e a 27 s27 := H26.follow
  let s28 := (put s27 4 (addr (u64At m (a.store+264)))).advancePC
  obtain ⟨step27,H28⟩ := readStep ha (s := s27) H27 4 0 264 (a.store+264)
    (by decide) (by decide) rfl (by rw [H27.right,← BitVec.ofNat_add])
    (fun _ hj => Or.inl (addr_within_sub he.storeFit (by omega : 264+8 ≤ a.extent) hj))
  let s29 := (put s28 4 (addr (a.store+start))).advancePC
  obtain ⟨step28,H29⟩ := logicalStep ha (s := s28) H28 4 (addr (a.store+start))
    (by decide) (by decide) (regOp .ADD (r 4) (r 0) (r 4)) rfl (by
      rw [addRegStep,H28.right]
      simp (config := {decide := true}) only [s28,getNext,getPutSame,he.blocks,BitVec.ofNat_add])
    (Event.mk.injEq .. |>.mpr ⟨H28.pc,H28.sp,rfl,rfl⟩) rfl rfl
  let s30 := (put s29 1 (addr (u64At m a.node))).advancePC
  obtain ⟨step29,H30⟩ := readStep ha (s := s29) H29 1 1 0 a.node
    (by decide) (by decide) rfl (by
      simp (config := {decide := true}) only [s29,s28,s27,s26,s25,s24,getNext,getPutOther,node,BitVec.add_zero])
    (fun _ hj => Or.inr (Or.inl (addr_within_sub he.nodeFit (by decide : 0+8 ≤ 8) hj)))
  let s31 := (put s30 8 (addr a.shape.bytes)).advancePC
  obtain ⟨step30,H31⟩ := logicalStep ha (s := s30) H30 8 (addr a.shape.bytes)
    (by decide) (by decide) (movZ 8 (BitVec.ofNat 16 a.shape.bytes)) rfl (by
      rw [movZStep]; cases a.shape <;> rfl)
    (Event.mk.injEq .. |>.mpr ⟨H30.pc,H30.sp,rfl,rfl⟩) rfl rfl
  obtain ⟨f,done,post⟩ := loop ⟨ok,good⟩ he ha a.size _ he.current he.current rfl _ H31
      (by simp (config := {decide := true}) only [s31,s30,s29,s28,s27,s26,s25,s24,getNext,getPutOther,getPutSame,slot,index] <;> rfl)
      (by simp (config := {decide := true}) only [s31,s30,s29,s28,s27,s26,s25,s24,getNext,getPutOther,getPutSame,slot,index] <;> rfl)
      (by simp (config := {decide := true}) only [s31,s30,s29,s28,s27,s26,s25,s24,getNext,getPutOther,getPutSame,slot,index] <;> rfl)
      (by simp (config := {decide := true}) only [s31,s30,s29,s28,s27,s26,s25,s24,getNext,getPutOther,getPutSame,slot,index] <;> rfl)
      (by simp (config := {decide := true}) only [s31,s30,s29,s28,s27,s26,s25,s24,getNext,getPutOther,getPutSame,slot,index] <;> rfl)
      (by simp (config := {decide := true}) only [s31, s30, s29, s28, s27, s26, s25, s24, getNext, getPutSame, getPutOther, getPc, getPS, jg] <;> rfl)
  exact ⟨f,step23 _ _ (step24 _ _ (step25 _ _ (step26 _ _ (step27 _ _ (step28 _ _ (step29 _ _ (step30 _ _ (done)))))))),post⟩


private theorem blockStep (p : Program) (s : State) (k : Shape) :
    p.evalInst (blockScale k) s = (put s 6 (get s 6 >>> amount k)).advancePC := by
  cases k <;> rfl

private theorem plusStep (p : Program) (s : State) :
    p.evalInst boundAdd s =
      ((put s 7 (get s 7 + 2)).setPState (AddWithCarry64 (get s 7) 2 false).2).advancePC := by
  simp [Program.evalInst, execInstWithSvc, evalAddSub, State.writeReg,
    State.readReg, boundAdd,addWithCarry64_false_res]

private theorem plusCarry (x : BitVec 64) :
    ConditionHolds .CS (AddWithCarry64 x 2 false).2 = decide (¬ x.toNat + 2 < 2^64) := by
  simp only [ConditionHolds, AddWithCarry64, Bool.false_eq_true, ite_false, BitVec.msb_eq_decide,BitVec.zero_add,
    BitVec.toNat_add,BitVec.toNat_setWidth,BitVec.toNat_ofNat, show (2 : BitVec 64).toNat = 2 from rfl]
  apply Bool.eq_iff_iff.mpr
  simp only [decide_eq_true_eq]
  omega

private theorem slotStep (p : Program) (s : State) :
    p.evalInst slotAddr s = (put s 2 (get s 0 + 64)).advancePC := by
  simp [Program.evalInst, execInstWithSvc, evalAddSub, State.writeReg,
    State.readReg, slotAddr,addWithCarry64_false_res]

private theorem condHI (x y : BitVec 64) :
    ConditionHolds .HI (AddWithCarry64 x (~~~y) true).2 = decide (y.toNat < x.toNat) := by
  simp only [ConditionHolds, subC, subZ]
  apply Bool.eq_iff_iff.mpr
  simp
  bv_omega

def finishCheck (e : Env) (m : Lantern.Reference.Memory) (a : Args) :=
  quiet e 22 :: tailLog e m a

def checkLog (e : Env) (m : Lantern.Reference.Memory) (a : Args) :=
  if justified m a = 0 then finishCheck e m a else
    quiet e 15 :: quiet e 16 ::
    (if source m a = justified m a then finishCheck e m a else
      quiet e 17 :: quiet e 18 ::
      (if ¬ source m a + 2 < 2^64 then [quiet e 40,quiet e 41] else
        quiet e 19 :: quiet e 20 ::
        (if now m a ≤ source m a + 2 then finishCheck e m a else quiet e 21 :: finishCheck e m a)))

def footprint (e : Env) (m : Lantern.Reference.Memory) (a : Args) :=
  readLog e 0 a.epoch :: readLog e 1 a.node :: readLog e 2 (a.store+264) ::
  quiet e 3 :: quiet e 4 :: quiet e 5 :: readLog e 6 (row a (index m a)+64) ::
  quiet e 7 :: readLog e 8 (row a (index m a)+88) :: readLog e 9 (row a (index m a)+128) ::
  quiet e 10 :: quiet e 11 :: quiet e 12 :: readLog e 13 (a.store+24) :: quiet e 14 :: checkLog e m a

private theorem passed {e : Env} {m : Lantern.Reference.Memory} {a : Args}
    (he : Entry m a) (ha : admitted e m a) (s22 : State) (H22 : Ready e a 22 s22)
    (node : get s22 1 = addr a.node) (v : Nat) (val : get s22 11 = addr v)
    (eq : eligible m a = some v) : Runs e m a s22 (finishCheck e m a) := by
  let s23 := (put s22 2 (addr a.slot)).advancePC
  obtain ⟨step22,H23⟩ := logicalStep ha (s := s22) H22 2 (addr a.slot)
    (by decide) (by decide) (slotAddr) rfl (by
      simp only [slotStep,H22.right,he.finalized,BitVec.ofNat_add] <;> rfl)
    (Event.mk.injEq .. |>.mpr ⟨H22.pc,H22.sp,rfl,rfl⟩) rfl rfl
  obtain ⟨f,walk,post⟩ := enter e m a he ha (by rw [eq];simp) _ H23
    (by rw [getNext,getPutOther _ _ _ _ (by decide),node])
    (by rw [getNext,getPutSame _ _ _ (by decide)])
    (by rw [getNext,getPutOther _ _ _ _ (by decide),val,gate,eq];rfl)
  exact ⟨f,step22 _ _ (walk),post⟩

private theorem checkVote {e : Env} {m : Lantern.Reference.Memory} {a : Args}
    (he : Entry m a) (ha : admitted e m a) (s14 : State) (H14 : Ready e a 14 s14)
    (node : get s14 1 = addr a.node) (j : get s14 6 = addr (justified m a))
    (vote : get s14 7 = addr (source m a)) (oneReg : get s14 11 = addr 1)
    (cur : get s14 12 = addr (now m a)) :
    Runs e m a s14 (quiet e 14 :: checkLog e m a) := by
  have lt := sourceLt m a
  have jl : justified m a < 2^64 := SeenSize.u64At_lt ..
  have cl : now m a < 2^64 := SeenSize.u64At_lt ..
  unfold checkLog
  have step14 : Fragment e s14 (e.prog.evalInst (.cbz .W64 false (r 6) 32) s14) (quiet e 14) :=
    one (s := s14) (i := ⟨14,by decide⟩) ha.1 (H14.mem.symm ▸ ha.2.loaded) H14.running H14.pc
      rfl rfl rfl (Event.mk.injEq .. |>.mpr ⟨H14.pc,H14.sp,rfl,rfl⟩)
  have br14 : e.prog.evalInst (.cbz .W64 false (r 6) 32) s14 =
      if justified m a = 0 then s14.setPC (s14.pc+32) else s14.advancePC := by
    change (if get s14 6 == 0 then s14.setPC (s14.pc+32) else s14.advancePC) = _
    simp only [j,beq_iff_eq,← BitVec.toNat_inj,wordNat jl,BitVec.toNat_zero] <;> rfl
  rw [br14] at step14
  by_cases h14 : justified m a = 0
  case pos =>
    simp only [ite_eq_left h14]
    rw [ite_eq_left h14] at step14
    obtain ⟨f,walk,post⟩ := passed he ha _ (H14.jump 32 (by decide))
      (by simp (config := {decide := true}) only [getNext, getPutSame, getPutOther, getPc, getPS, node] <;> rfl) 1
      (by simp (config := {decide := true}) only [getNext, getPutSame, getPutOther, getPc, getPS, oneReg] <;> rfl)
      (by rw [eligible,check,ite_eq_left h14])
    exact ⟨f,step14 _ _ (walk),post⟩
  simp only [ite_eq_right h14]
  rw [ite_eq_right (h14)] at step14
  let s15 := s14.advancePC
  have H15 : Ready e a 15 s15 := H14.follow
  let s16 := (s15.setPState (AddWithCarry64 (addr (source m a)) (~~~(addr (justified m a))) true).2).advancePC
  have step15 : Fragment e s15 s16 (quiet e 15) :=
    one (s := s15) (i := ⟨15,by decide⟩) ha.1 (H15.mem.symm ▸ ha.2.loaded) H15.running H15.pc
      rfl rfl (by
        change e.prog.evalInst (regOp .SUBS .xzr (r 7) (r 6)) s15 = _
        rw [cmpStep]
        simp (config := {decide := true}) only [s16, s15, getNext, getPutSame, getPutOther, getPc, getPS, vote, j] <;> rfl)
      (Event.mk.injEq .. |>.mpr ⟨H15.pc,H15.sp,rfl,rfl⟩)
  have H16 : Ready e a 16 s16 := H15.flags _
  have step16 : Fragment e s16 (e.prog.evalInst (.bCond .EQ 24) s16) (quiet e 16) :=
    one (s := s16) (i := ⟨16,by decide⟩) ha.1 (H16.mem.symm ▸ ha.2.loaded) H16.running H16.pc
      rfl rfl rfl (Event.mk.injEq .. |>.mpr ⟨H16.pc,H16.sp,rfl,rfl⟩)
  have br16 : e.prog.evalInst (.bCond .EQ 24) s16 =
      if source m a = justified m a then s16.setPC (s16.pc+24) else s16.advancePC := by
    change (if ConditionHolds .EQ (AddWithCarry64 (addr (source m a)) (~~~(addr (justified m a))) true).2 then s16.setPC (s16.pc+24) else s16.advancePC) = _
    simp only [condEQ,decide_eq_true_eq,← BitVec.toNat_inj,wordNat jl,wordNat lt]
  rw [br16] at step16
  by_cases h16 : source m a = justified m a
  case pos =>
    simp only [ite_eq_left h16]
    rw [ite_eq_left h16] at step16
    obtain ⟨f,walk,post⟩ := passed he ha _ (H16.jump 24 (by decide))
      (by simp (config := {decide := true}) only [s16, s15, getNext, getPutSame, getPutOther, getPc, getPS, node] <;> rfl) 1
      (by simp (config := {decide := true}) only [s16, s15, getNext, getPutSame, getPutOther, getPc, getPS, oneReg] <;> rfl)
      (by rw [eligible,check,ite_eq_right h14,ite_eq_left h16])
    exact ⟨f,step14 _ _ (step15 _ _ (step16 _ _ (walk))),post⟩
  simp only [ite_eq_right h16]
  rw [ite_eq_right (h16)] at step16
  let s17 := s16.advancePC
  have H17 : Ready e a 17 s17 := H16.follow
  let s18 := ((put s17 7 (addr (source m a+2))).setPState (AddWithCarry64 (addr (source m a)) 2 false).2).advancePC
  have step17 : Fragment e s17 s18 (quiet e 17) :=
    one (s := s17) (i := ⟨17,by decide⟩) ha.1 (H17.mem.symm ▸ ha.2.loaded) H17.running H17.pc
      rfl rfl (by
        change e.prog.evalInst boundAdd s17 = _
        rw [plusStep]
        simp only [s18,s17,s16,s15,getNext,getPS,vote,BitVec.ofNat_add] <;> rfl)
      (Event.mk.injEq .. |>.mpr ⟨H17.pc,H17.sp,rfl,rfl⟩)
  have H18 : Ready e a 18 s18 := by
    refine ⟨advancePcAt (s := (put s17 7 _).setPState _) H17.pc,H17.running,H17.mem,H17.sp,H17.fp,?_,?_,?_⟩
    · simp (config := {decide := true}) only [s18,getNext,getPS,getPutOther,H17.right]
    · simp (config := {decide := true}) only [s18,getNext,getPS,getPutOther,H17.out]
    · intro j lo up
      simp only [s18,getNext,getPS,getPutOther _ _ _ _ (apartReg lo up (by decide : 7 < 18)),H17.saved j lo up]
  have step18 : Fragment e s18 (e.prog.evalInst (.bCond .CS 88) s18) (quiet e 18) :=
    one (s := s18) (i := ⟨18,by decide⟩) ha.1 (H18.mem.symm ▸ ha.2.loaded) H18.running H18.pc
      rfl rfl rfl (Event.mk.injEq .. |>.mpr ⟨H18.pc,H18.sp,rfl,rfl⟩)
  have br18 : e.prog.evalInst (.bCond .CS 88) s18 =
      if ¬ source m a + 2 < 2^64 then s18.setPC (s18.pc+88) else s18.advancePC := by
    change (if ConditionHolds .CS (AddWithCarry64 (addr (source m a)) 2 false).2 then s18.setPC (s18.pc+88) else s18.advancePC) = _
    simp only [plusCarry,wordNat lt,decide_eq_true_eq]
  rw [br18] at step18
  by_cases h18 : ¬ source m a + 2 < 2^64
  case pos =>
    simp only [ite_eq_left h18]
    rw [ite_eq_left h18] at step18
    obtain ⟨f,walk,post⟩ := err4 he ha _ (H18.jump 88 (by decide)) (early (by rw [eligible,check,ite_eq_right h14,ite_eq_right h16,ite_eq_right h18]))
    exact ⟨f,step14 _ _ (step15 _ _ (step16 _ _ (step17 _ _ (step18 _ _ (walk))))),post⟩
  simp only [ite_eq_right h18]
  rw [ite_eq_right (h18)] at step18
  let s19 := s18.advancePC
  have H19 : Ready e a 19 s19 := H18.follow
  have fit := Classical.byContradiction h18
  let s20 := (s19.setPState (AddWithCarry64 (addr (source m a+2)) (~~~(addr (now m a))) true).2).advancePC
  have step19 : Fragment e s19 s20 (quiet e 19) :=
    one (s := s19) (i := ⟨19,by decide⟩) ha.1 (H19.mem.symm ▸ ha.2.loaded) H19.running H19.pc
      rfl rfl (by
        change e.prog.evalInst (regOp .SUBS .xzr (r 7) (r 12)) s19 = _
        rw [cmpStep]
        simp (config := {decide := true}) only [s20, s19, s18, s17, s16, s15, getNext, getPutSame, getPutOther, getPc, getPS, cur] <;> rfl)
      (Event.mk.injEq .. |>.mpr ⟨H19.pc,H19.sp,rfl,rfl⟩)
  have H20 : Ready e a 20 s20 := H19.flags _
  have step20 : Fragment e s20 (e.prog.evalInst (.bCond .CS 8) s20) (quiet e 20) :=
    one (s := s20) (i := ⟨20,by decide⟩) ha.1 (H20.mem.symm ▸ ha.2.loaded) H20.running H20.pc
      rfl rfl rfl (Event.mk.injEq .. |>.mpr ⟨H20.pc,H20.sp,rfl,rfl⟩)
  have br20 : e.prog.evalInst (.bCond .CS 8) s20 =
      if now m a ≤ source m a + 2 then s20.setPC (s20.pc+8) else s20.advancePC := by
    change (if ConditionHolds .CS (AddWithCarry64 (addr (source m a+2)) (~~~(addr (now m a))) true).2 then s20.setPC (s20.pc+8) else s20.advancePC) = _
    simp only [ConditionHolds,subC,decide_eq_true_eq,wordNat cl,wordNat fit]
  rw [br20] at step20
  by_cases h20 : now m a ≤ source m a + 2
  case pos =>
    simp only [ite_eq_left h20]
    rw [ite_eq_left h20] at step20
    obtain ⟨f,walk,post⟩ := passed he ha _ (H20.jump 8 (by decide))
      (by simp (config := {decide := true}) only [s20, s19, s18, s17, s16, s15, getNext, getPutSame, getPutOther, getPc, getPS, node] <;> rfl) 1
      (by simp (config := {decide := true}) only [s20, s19, s18, s17, s16, s15, getNext, getPutSame, getPutOther, getPc, getPS, oneReg] <;> rfl)
      (by rw [eligible,check,ite_eq_right h14,ite_eq_right h16,ite_eq_left fit,ite_eq_left h20])
    exact ⟨f,step14 _ _ (step15 _ _ (step16 _ _ (step17 _ _ (step18 _ _ (step19 _ _ (step20 _ _ (walk))))))),post⟩
  simp only [ite_eq_right h20]
  rw [ite_eq_right (h20)] at step20
  let s21 := s20.advancePC
  have H21 : Ready e a 21 s21 := H20.follow
  let s22 := (put s21 11 (addr 0)).advancePC
  obtain ⟨step21,H22⟩ := logicalStep ha (s := s21) H21 11 (addr 0)
    (by decide) (by decide) (movZ 11 0) rfl (by
      rw [movZStep];rfl)
    (Event.mk.injEq .. |>.mpr ⟨H21.pc,H21.sp,rfl,rfl⟩) rfl rfl
  obtain ⟨f,walk,post⟩ := passed he ha _ H22
    (by simp (config := {decide := true}) only [s22, s21, s20, s19, s18, s17, s16, s15, getNext, getPutSame, getPutOther, getPc, getPS, node] <;> rfl) 0
    (by rw [getNext,getPutSame _ _ _ (by decide)])
    (by rw [eligible,check,ite_eq_right h14,ite_eq_right h16,ite_eq_left fit,ite_eq_right h20])
  exact ⟨f,step14 _ _ (step15 _ _ (step16 _ _ (step17 _ _ (step18 _ _ (step19 _ _ (step20 _ _ (step21 _ _ (walk)))))))),post⟩
theorem execution (e : Env) (m : Lantern.Reference.Memory) (a : Args)
    (he : Entry m a) (ha : admitted e m a) :
    Runs e m a e.state (footprint e m a) := by
  let s0 := e.state
  have H0 : Ready e a 0 s0 :=
    ⟨by simpa [s0,pcAt,ha.1.offset] using ha.2.pc,ha.2.running,rfl,rfl,rfl,
      ha.2.argRegs 0 (by simp [argsList]),ha.2.argRegs 3 (by simp [argsList]),fun _ _ _ => rfl⟩
  have base : get s0 0 = addr a.store := ha.2.argRegs 0 (by simp [argsList])
  have node : get s0 1 = addr a.node := ha.2.argRegs 1 (by simp [argsList])
  have epoch : get s0 2 = addr a.epoch := ha.2.argRegs 2 (by simp [argsList])
  have room := bounds he he.current
  have fit := room
  unfold offset start at fit
  let s1 := (put s0 12 (addr (now m a))).advancePC
  obtain ⟨step0,H1⟩ := readStep ha (s := s0) H0 12 2 0 (a.epoch)
    (by decide) (by decide) rfl (by rw [BitVec.add_zero,epoch])
    (fun _ hj => Or.inr (Or.inr (Or.inr (addr_within_sub he.epochFit (by decide : 0+8 ≤ 8) hj))))
  let s2 := (put s1 5 (addr (index m a))).advancePC
  obtain ⟨step1,H2⟩ := readStep ha (s := s1) H1 5 1 0 (a.node)
    (by decide) (by decide) rfl (by simp (config := {decide := true}) only [s1, getNext, getPutSame, getPutOther, getPc, getPS, node, BitVec.add_zero] <;> rfl)
    (fun _ hj => Or.inr (Or.inl (addr_within_sub he.nodeFit (by decide : 0+8 ≤ 8) hj)))
  let s3 := (put s2 4 (addr (u64At m (a.store+264)))).advancePC
  obtain ⟨step2,H3⟩ := readStep ha (s := s2) H2 4 0 264 (a.store+264)
    (by decide) (by decide) rfl (by simp (config := {decide := true}) only [s2, s1, getNext, getPutSame, getPutOther, getPc, getPS, base, ← BitVec.ofNat_add] <;> rfl)
    (fun _ hj => Or.inl (addr_within_sub he.storeFit (by omega : 264+8 ≤ a.extent) hj))
  let s4 := (put s3 4 (addr (a.store+start))).advancePC
  obtain ⟨step3,H4⟩ := logicalStep ha (s := s3) H3 4 (addr (a.store+start))
    (by decide) (by decide) (regOp .ADD (r 4) (r 0) (r 4)) rfl (by
      rw [addRegStep,H3.right]; simp (config := {decide := true}) only [s3, getNext, getPutSame, getPutOther, getPc, getPS, he.blocks, BitVec.ofNat_add] <;> rfl)
    (Event.mk.injEq .. |>.mpr ⟨H3.pc,H3.sp,rfl,rfl⟩) rfl rfl
  let s5 := (put s4 8 (addr a.shape.bytes)).advancePC
  obtain ⟨step4,H5⟩ := logicalStep ha (s := s4) H4 8 (addr a.shape.bytes)
    (by decide) (by decide) (movZ 8 (BitVec.ofNat 16 a.shape.bytes)) rfl (by
      rw [movZStep];cases a.shape <;> rfl)
    (Event.mk.injEq .. |>.mpr ⟨H4.pc,H4.sp,rfl,rfl⟩) rfl rfl
  let s6 := (put s5 5 (addr (row a (index m a)))).advancePC
  obtain ⟨step5,H6⟩ := logicalStep ha (s := s5) H5 5 (addr (row a (index m a)))
    (by decide) (by decide) (.dataProc3 .W64 .MADD (r 5) (r 5) (r 8) (r 4)) rfl (by
      change (put s5 5 (get s5 4 + get s5 5 * get s5 8)).advancePC = _
      simp (config := {decide := true}) only [s5, s4, s3, s2, getNext, getPutSame, getPutOther, getPc, getPS, rowAddr] <;> rfl)
    (Event.mk.injEq .. |>.mpr ⟨H5.pc,H5.sp,rfl,rfl⟩) rfl rfl
  let s7 := (put s6 6 (addr (height m a (index m a)))).advancePC
  obtain ⟨step6,H7⟩ := readStep ha (s := s6) H6 6 5 64 (row a (index m a)+64)
    (by decide) (by decide) rfl (by simp (config := {decide := true}) only [s6, getNext, getPutSame, getPutOther, getPc, getPS, ← BitVec.ofNat_add] <;> rfl)
    (fun _ hj => by rw [row,Nat.add_assoc];exact Or.inl (addr_within_sub he.storeFit (by omega : (offset a (index m a)+64)+8 ≤ a.extent) hj))
  let s8 := (put s7 6 (addr (blockEpoch m a))).advancePC
  obtain ⟨step7,H8⟩ := logicalStep ha (s := s7) H7 6 (addr (blockEpoch m a))
    (by decide) (by decide) (blockScale a.shape) rfl (by
      have eq : amount a.shape = ComputeEpochAtSlot.log2SlotsPerEpoch a.preset := by
        rw [amountEq];cases a.preset <;> rfl
      rw [blockStep,eq]; simp (config := {decide := true}) only [s7, getNext, getPutSame, getPutOther, getPc, getPS, blockShift] <;> rfl)
    (Event.mk.injEq .. |>.mpr ⟨H7.pc,H7.sp,rfl,rfl⟩) rfl rfl
  let s9 := (put s8 7 (addr (realized m a))).advancePC
  obtain ⟨step8,H9⟩ := readStep ha (s := s8) H8 7 5 88 (row a (index m a)+88)
    (by decide) (by decide) rfl (by simp (config := {decide := true}) only [s8, s7, s6, getNext, getPutSame, getPutOther, getPc, getPS, ← BitVec.ofNat_add] <;> rfl)
    (fun _ hj => by rw [row,Nat.add_assoc];exact Or.inl (addr_within_sub he.storeFit (by omega : (offset a (index m a)+88)+8 ≤ a.extent) hj))
  let s10 := (put s9 9 (addr (pulled m a))).advancePC
  obtain ⟨step9,H10⟩ := readStep ha (s := s9) H9 9 5 128 (row a (index m a)+128)
    (by decide) (by decide) rfl (by simp (config := {decide := true}) only [s9, s8, s7, s6, getNext, getPutSame, getPutOther, getPc, getPS, ← BitVec.ofNat_add] <;> rfl)
    (fun _ hj => by rw [row,Nat.add_assoc];exact Or.inl (addr_within_sub he.storeFit (by omega : (offset a (index m a)+128)+8 ≤ a.extent) hj))
  let s11 := (s10.setPState (AddWithCarry64 (addr (now m a)) (~~~(addr (blockEpoch m a))) true).2).advancePC
  have step10 : Fragment e s10 s11 (quiet e 10) :=
    one (s := s10) (i := ⟨10,by decide⟩) ha.1 (H10.mem.symm ▸ ha.2.loaded) H10.running H10.pc
      rfl rfl (by
        change e.prog.evalInst (regOp .SUBS .xzr (r 12) (r 6)) s10 = _
        rw [cmpStep]
        simp (config := {decide := true}) only [s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, getNext, getPutSame, getPutOther, getPc, getPS] <;> rfl)
      (Event.mk.injEq .. |>.mpr ⟨H10.pc,H10.sp,rfl,rfl⟩)
  have H11 : Ready e a 11 s11 := H10.flags _
  let s12 := (put s11 7 (addr (source m a))).advancePC
  obtain ⟨step11,H12⟩ := logicalStep ha (s := s11) H11 7 (addr (source m a))
    (by decide) (by decide) (pickSource) rfl (by
      change (put s11 7 (if ConditionHolds .HI (AddWithCarry64 (addr (now m a)) (~~~(addr (blockEpoch m a))) true).2 then get s11 9 else get s11 7)).advancePC = _
      have n : now m a < 2^64 := SeenSize.u64At_lt ..
      simp (config := {decide := true}) only [condHI,wordNat n,wordNat (blockLt m a),decide_eq_true_eq,s11,s10,s9,getNext,getPS,getPutSame,getPutOther,source]
      split <;> rfl)
    (Event.mk.injEq .. |>.mpr ⟨H11.pc,H11.sp,rfl,rfl⟩) rfl rfl
  let s13 := (put s12 11 (addr 1)).advancePC
  obtain ⟨step12,H13⟩ := logicalStep ha (s := s12) H12 11 (addr 1)
    (by decide) (by decide) (movZ 11 1) rfl (by
      rw [movZStep];rfl)
    (Event.mk.injEq .. |>.mpr ⟨H12.pc,H12.sp,rfl,rfl⟩) rfl rfl
  let s14 := (put s13 6 (addr (justified m a))).advancePC
  obtain ⟨step13,H14⟩ := readStep ha (s := s13) H13 6 0 24 (a.store+24)
    (by decide) (by decide) rfl (by simp (config := {decide := true}) only [s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, getNext, getPutSame, getPutOther, getPc, getPS, base, ← BitVec.ofNat_add] <;> rfl)
    (fun _ hj => Or.inl (addr_within_sub he.storeFit (by omega : 24+8 ≤ a.extent) hj))
  obtain ⟨f,walk,post⟩ := checkVote he ha _ H14
    (by simp (config := {decide := true}) only [s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, getNext, getPutSame, getPutOther, getPc, getPS, node] <;> rfl)
    (by simp (config := {decide := true}) only [s14, getNext, getPutSame, getPutOther, getPc, getPS, node] <;> rfl)
    (by simp (config := {decide := true}) only [s14, s13, s12, getNext, getPutSame, getPutOther, getPc, getPS, node] <;> rfl)
    (by simp (config := {decide := true}) only [s14, s13, getNext, getPutSame, getPutOther, getPc, getPS, node] <;> rfl)
    (by simp (config := {decide := true}) only [s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, getNext, getPutSame, getPutOther, getPc, getPS, node] <;> rfl)
  exact ⟨f,step0 _ _ (step1 _ _ (step2 _ _ (step3 _ _ (step4 _ _ (step5 _ _ (step6 _ _ (step7 _ _ (step8 _ _ (step9 _ _ (step10 _ _ (step11 _ _ (step12 _ _ (step13 _ _ (walk)))))))))))))),post⟩
structure Safe (e : Env) (a : Args) (l : List Event) (fuel : Nat) : Prop where
  sp : ∀ ev ∈ l, ev.low = e.state.sp
  silent : calls e l = []
  accesses : ∀ x ∈ l.flatMap Event.accesses,
    (∃ d, d+8 ≤ 8 ∧ x = ⟨true,addr (a.out+d),8⟩) ∨
      (∃ d, d+8 ≤ a.extent ∧ x = ⟨false,addr (a.store+d),8⟩) ∨
      (∃ d, d+8 ≤ 8 ∧ x = ⟨false,addr (a.node+d),8⟩) ∨
      (∃ d, d+8 ≤ 40 ∧ x = ⟨false,addr (a.slot+d),8⟩) ∨
      x = ⟨false,addr a.epoch,8⟩
  steps : l.length ≤ fuel

private theorem Safe.add {e : Env} {a : Args} {l : List Event} {fuel : Nat}
    (h : Safe e a l fuel) (i : Nat) (xs : List DataAccess)
    (ok : ∀ x ∈ xs, (∃ d, d+8 ≤ 8 ∧ x = ⟨true,addr (a.out+d),8⟩) ∨
      (∃ d, d+8 ≤ a.extent ∧ x = ⟨false,addr (a.store+d),8⟩) ∨
      (∃ d, d+8 ≤ 8 ∧ x = ⟨false,addr (a.node+d),8⟩) ∨
      (∃ d, d+8 ≤ 40 ∧ x = ⟨false,addr (a.slot+d),8⟩) ∨
      x = ⟨false,addr a.epoch,8⟩) :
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
    (h : Safe e a l fuel) (i d : Nat) (ok : d+8 ≤ 8) :
    Safe e a (writeLog e i (a.out+d) :: l) (fuel+1) :=
  h.add i _ (fun _ hx => Or.inl ⟨d,ok,List.mem_singleton.mp hx⟩)

private theorem Safe.store {e : Env} {a : Args} {l : List Event} {fuel : Nat}
    (h : Safe e a l fuel) (i d : Nat) (ok : d+8 ≤ a.extent) :
    Safe e a (readLog e i (a.store+d) :: l) (fuel+1) :=
  h.add i _ (fun _ hx => Or.inr (Or.inl ⟨d,ok,List.mem_singleton.mp hx⟩))

private theorem Safe.node {e : Env} {a : Args} {l : List Event} {fuel : Nat}
    (h : Safe e a l fuel) (i d : Nat) (ok : d+8 ≤ 8) :
    Safe e a (readLog e i (a.node+d) :: l) (fuel+1) :=
  h.add i _ (fun _ hx => Or.inr (Or.inr (Or.inl ⟨d,ok,List.mem_singleton.mp hx⟩)))

private theorem Safe.slot {e : Env} {a : Args} {l : List Event} {fuel : Nat}
    (h : Safe e a l fuel) (i d : Nat) (ok : d+8 ≤ 40) :
    Safe e a (readLog e i (a.slot+d) :: l) (fuel+1) :=
  h.add i _ (fun _ hx => Or.inr (Or.inr (Or.inr (Or.inl ⟨d,ok,List.mem_singleton.mp hx⟩))))

private theorem Safe.raise {e : Env} {a : Args} {l : List Event} {u v : Nat}
    (h : Safe e a l u) (le : u ≤ v) : Safe e a l v :=
  ⟨h.sp,h.silent,h.accesses,Nat.le_trans h.steps le⟩


private theorem safe (e : Env) (m : Lantern.Reference.Memory) (a : Args) (he : Entry m a)
    (fuel i : Nat) (live : i < a.size) :
    Safe e a (walkLog e m a fuel i) (8*fuel+24) := by
  have nil : Safe e a [] 0 := ⟨by simp,rfl,by simp,by simp⟩
  induction fuel generalizing i with
  | zero => rw [walkLog]; exact nil.raise (by omega)
  | succ fuel ih =>
    have fit := bounds he live
    have tail : Safe e a (if parent m a i = missing then missLog e
        else walkLog e m a fuel (parent m a i)) (8*fuel+24) := by
      split
      · exact ((nil.skip 39).skip 38).raise (by omega)
      next h => exact ih _ (Nat.lt_trans ((he.order i live).resolve_left h) live)
    rw [walkLog]
    split
    · have hit : Safe e a (finishLog e a i) 24 := by
        simp only [finishLog,row,Nat.add_assoc]
        have endLog := ((((((((nil.skip 65).skip 64).out 63 0 (by decide)).skip 62).skip 61).skip 60).slot 59 0 (by decide)).skip 58).skip 57
        have t3 := (((endLog.skip 56).skip 55).slot 54 32 (by decide)).store 53 (offset a i+24) (by omega)
        have t2 := (((t3.skip 52).skip 51).slot 50 24 (by decide)).store 49 (offset a i+16) (by omega)
        have t1 := (((t2.skip 48).skip 47).slot 46 16 (by decide)).store 45 (offset a i+8) (by omega)
        exact ((t1.skip 44).slot 43 8 (by decide)).store 42 (offset a i) (by omega)
      rw [show row a i + 64 = a.store + (offset a i + 64) from Nat.add_assoc ..]
      exact ((((hit.skip 34).skip 33).store 32 (offset a i+64) (by omega)).skip 31).raise (by omega)
    unfold walkLogRest
    simp only [row,Nat.add_assoc]
    exact (((((((tail.skip 37).skip 36).store 35 (offset a i+80) (by omega)).skip 34).skip 33).store 32 (offset a i+64) (by omega)).skip 31).raise (by omega)

private theorem tailSafe (e : Env) (m : Lantern.Reference.Memory) (a : Args) (he : Entry m a) :
    Safe e a (tailLog e m a) (8*a.size+32) := by
  have fit := bounds he he.current
  unfold offset start at fit
  have tail := safe e m a he a.size _ he.current
  unfold tailLog
  split
  · have nil : Safe e a [] 0 := ⟨by simp,rfl,by simp,by simp⟩
    exact ((((((nil.skip 41).skip 40).skip 26).skip 25).skip 24).slot 23 0 (by decide)).raise (by omega)
  · have w := (((tail.skip 30).node 29 0 (by decide)).skip 28).store 27 264 (by omega)
    exact ((((w.skip 26).skip 25).skip 24).slot 23 0 (by decide)).raise (by omega)

theorem safety (e : Env) (m : Lantern.Reference.Memory) (a : Args) (he : Entry m a) :
    Safe e a (footprint e m a) (stepBound m a) := by
  have fit := bounds he he.current
  have cap := fit
  unfold offset start at cap
  have pass : Safe e a (finishCheck e m a) (8*a.size+33) := (tailSafe e m a he).skip 22
  have last : Safe e a (checkLog e m a) (8*a.size+40) := by
    have nil : Safe e a [] 0 := ⟨by simp,rfl,by simp,by simp⟩
    unfold checkLog
    split
    · exact pass.raise (by omega)
    split
    · exact ((pass.skip 16).skip 15).raise (by omega)
    split
    · exact ((((((nil.skip 41).skip 40).skip 18).skip 17).skip 16).skip 15).raise (by omega)
    split
    · exact ((((((pass.skip 20).skip 19).skip 18).skip 17).skip 16).skip 15).raise (by omega)
    exact (((((((pass.skip 21).skip 20).skip 19).skip 18).skip 17).skip 16).skip 15)
  have w := (((((last.skip 14).store 13 24 (by omega)).skip 12).skip 11).skip 10)
  have v := (((w.store 9 (offset a (index m a)+128) (by omega)).store 8 (offset a (index m a)+88) (by omega)).skip 7).store 6 (offset a (index m a)+64) (by omega)
  have u := ((((v.skip 5).skip 4).skip 3).store 2 264 (by omega)).node 1 0 (by decide)
  simp only [footprint,row,Nat.add_assoc]
  exact u.add 0 _ (fun _ hx => Or.inr (Or.inr (Or.inr (Or.inr (List.mem_singleton.mp hx)))))
private theorem access {e : Env} {m : Lantern.Reference.Memory} {a : Args} (he : Entry m a)
    {l : List Event} (hs : Safe e a l (stepBound m a))
    (w : Bool) (q : Lantern.Reference.Address) (h : q ∈ dataBytes e w l) :
    if w then contract.writable m a q else contract.readable m a q := by
  obtain ⟨x,hx,hq⟩ := List.mem_flatMap.mp (List.mem_filter.mp h).1
  obtain ⟨hx,hw⟩ := List.mem_filter.mp hx
  rw [← beq_iff_eq.mp hw]
  obtain ⟨j,hj,rfl⟩ := List.mem_map.mp hq
  rcases hs.accesses _ hx with ⟨d,hd,rfl⟩ | ⟨d,hd,rfl⟩ | ⟨d,hd,rfl⟩ | ⟨d,hd,rfl⟩ | rfl
  · exact addr_within_sub he.outFits hd (List.mem_range.mp hj)
  · exact Or.inl (addr_within_sub he.storeFit hd (List.mem_range.mp hj))
  · exact Or.inr (Or.inl (addr_within_sub he.nodeFit hd (List.mem_range.mp hj)))
  · exact Or.inr (Or.inr (Or.inl (addr_within_sub he.slotFit hd (List.mem_range.mp hj))))
  · exact Or.inr (Or.inr (Or.inr (addr_within_sub he.epochFit (by decide : 0+8 ≤ 8) (List.mem_range.mp hj))))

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
    (tgt : target m₁ a = target m₂ a) (idx : index m₁ a = index m₂ a) (ep : now m₁ a = now m₂ a) :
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
      · simp only [walkLog,walkLogRest,← par,hgt,CheckpointBlock.scaled,tgt,ite_eq_left lost,missLog,finishLog,readLog,writeLog,quiet,pcAt,hb,hs]
      have step := ih _ (Nat.lt_trans ((he.order i live).resolve_left lost) live)
      simp only [walkLog,walkLogRest,← par,hgt,CheckpointBlock.scaled,tgt,ite_eq_right lost,step,missLog,finishLog,readLog,writeLog,quiet,pcAt,hb,hs]
  have first := aux a.size _ he.current
  have fit := bounds he he.current
  have ht : height m₁ a (index m₁ a) = height m₂ a (index m₁ a) := by
    unfold height row
    rw [Nat.add_assoc]
    exact st _ (by omega)
  have jr : realized m₁ a = realized m₂ a := by
    unfold realized row
    rw [← idx,Nat.add_assoc]
    exact st _ (by omega)
  have jp : pulled m₁ a = pulled m₂ a := by
    unfold pulled row
    rw [← idx,Nat.add_assoc]
    exact st _ (by omega)
  have jt : justified m₁ a = justified m₂ a := by
    unfold offset start at fit
    exact st _ (by omega)
  have be : blockEpoch m₁ a = blockEpoch m₂ a := by
    unfold blockEpoch
    rw [← idx,ht]
  have so : source m₁ a = source m₂ a := by rw [source,source,jp,jr,be,ep]
  simp only [footprint,checkLog,finishCheck,tailLog,jt,so,ep,CheckpointBlock.high,tgt,← idx,first,missLog,finishLog,readLog,writeLog,quiet,pcAt,hb,hs]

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
  have nd (d : Nat) (hd : d+8 ≤ 8) :
      u64At m₁ (a.node+d) = u64At m₂ (a.node+d) := by
    apply GetMaxPayloadGasLimit.u64At_congr
    intro j hj
    apply hm _ _ (fun h => h)
    rw [show addr (a.node+d+j) = addr (a.node+d) + addr j from BitVec.ofNat_add ..]
    exact Or.inr (Or.inl (addr_within_sub he.nodeFit hd hj))
  have sl (d : Nat) (hd : d+8 ≤ 40) :
      u64At m₁ (a.slot+d) = u64At m₂ (a.slot+d) := by
    apply GetMaxPayloadGasLimit.u64At_congr
    intro j hj
    apply hm _ _ (fun h => h)
    rw [show addr (a.slot+d+j) = addr (a.slot+d) + addr j from BitVec.ofNat_add ..]
    exact Or.inr (Or.inr (Or.inl (addr_within_sub he.slotFit hd hj)))
  have tgt : target m₁ a = target m₂ a := sl 0 (by decide)
  have idx : index m₁ a = index m₂ a := nd 0 (by decide)
  have ep : now m₁ a = now m₂ a := by
    apply GetMaxPayloadGasLimit.u64At_congr
    intro j hj
    apply hm _ _ (fun h => h)
    rw [show addr (a.epoch+j) = addr a.epoch + addr j from BitVec.ofNat_add ..]
    exact Or.inr (Or.inr (Or.inr (addr_within_sub he.epochFit (by decide : 0+8 ≤ 8) hj)))
  exact pathByWords he hp.1 hp.2.2.2.2.2.1 st tgt idx ep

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

abbrev ControlTrace := Lantern.Reference.ViableLeaf.ControlTrace machine controlExecution

theorem controlTrace : ControlTrace := by
  intro e₁ e₂ m₁ m₂ a f₁ f₂ pcs₁ pcs₂ he₁ he₂ ha₁ ha₂ hp hm ex₁ ex₂
  obtain ⟨_, hw₁, _⟩ := execution e₁ m₁ a he₁ ha₁
  obtain ⟨_, hw₂, _⟩ := execution e₂ m₂ a he₂ ha₂
  obtain ⟨t₁, hx₁, rfl⟩ := ex₁
  obtain ⟨t₂, hx₂, rfl⟩ := ex₂
  rw [(DWalk.unique hx₁ hw₁).2, (DWalk.unique hx₂ hw₂).2]
  exact congrArg (List.map Event.pc) (sameLog he₁ hp hm)

private def sampleArgs : Args := ⟨⟨.minimal, .gloas, 0x2000038, 0x2010000, 0x2000078, 0x2100000, 2552, 1⟩, 0x2020000⟩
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
  cells := fun p => if sampleBase.toNat ≤ p.toNat ∧ p.toNat < sampleBase.toNat + 264 then
    some (some Perm.rx, (sampleProg).code[(p - sampleBase).toNat]!)
    else some (some Perm.rw, sampleData p)
}
private def sampleEnv : Env := {
  state := {
    pc := sampleBase
    sp := 0x3000000
    regs := (((RegFile.empty.write 0 (addr sampleArgs.store)).write 1 (addr sampleArgs.node)).write 2 (addr sampleArgs.epoch)).write 3 (addr sampleArgs.out)
    mem := (sampleMem)
    status := .Running
  }
  prog := (sampleProg)
  base := sampleBase
  textBytes := 264
  calleeName := fun _ => ""
  mkEvent := event
  stackBytes := 0
  entryOffset := 0
}

private theorem sampleLoaded : (sampleProg).CodeLoaded (sampleMem) := by
  unfold Program.CodeLoaded
  refine ⟨by decide, by decide, ?_⟩
  intro i hi
  change i < 264 at hi
  have hp : (sampleBase + addr i).toNat = 0x37b040 + i := by
    rw [BitVec.toNat_add, BitVec.toNat_ofNat, show sampleBase.toNat = 0x37b040 from rfl,
      Nat.mod_eq_of_lt (by omega : i < 2 ^ 64), Nat.mod_eq_of_lt (by omega)]
  have hi' : (sampleBase + addr i - sampleBase).toNat = i := by
    rw [show sampleBase + addr i - sampleBase = addr i by bv_omega]
    rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]
  have hc : (sampleMem).cells (sampleBase + addr i) = some (some Perm.rx, (sampleProg).code[i]) := by
    simp only [sampleMem, hp, show sampleBase.toNat = 0x37b040 from rfl, hi']
    rw [ite_eq_left (by omega : 0x37b040 ≤ 0x37b040 + i ∧ 0x37b040 + i < 0x37b040 + 264),
      getElem!_pos (sampleProg).code i hi]
  change (sampleMem).read8 (sampleBase + addr i) = _ ∧ (sampleMem).perm (sampleBase + addr i) = some Perm.rx ∧
    (sampleMem).isLazyFree (sampleBase + addr i) = false
  simp [Arm64.Memory.read8, Arm64.Memory.perm, Arm64.Memory.isLazyFree, hc] <;> exact ⟨rfl, rfl⟩

private theorem samplePerm (q : Lantern.Reference.Address) (hq : 0x37b040 + 264 ≤ q.toNat) :
    (sampleMem).canRead q 1 = true ∧ (sampleMem).canWrite q 1 = true := by
  have hc : (sampleMem).cells q = some (some Perm.rw, sampleData q) := by
    change (if 0x37b040 ≤ q.toNat ∧ q.toNat < 0x37b040 + 264 then _ else _) = _
    rw [ite_eq_right (by omega : ¬(0x37b040 ≤ q.toNat ∧ q.toNat < 0x37b040 + 264))]
  simp only [Arm64.Memory.canRead, Arm64.Memory.canWrite, Arm64.Memory.allPerm, Arm64.Memory.allNoLazyFree,
    Arm64.Memory.perm, Arm64.Memory.isLazyFree, hc]
  exact ⟨rfl, rfl⟩

theorem nonVacuity : ∃ e m a, contract.entry m a ∧ (machine).admissible e m a := by
  refine ⟨(sampleEnv), (sampleMem).read8, sampleArgs, ?_, ?_⟩
  · change Entry (sampleMem).read8 sampleArgs
    refine ⟨?_,rfl,rfl,by unfold Fits;decide,by decide,by unfold Apart;decide⟩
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
      change 0x2100000 ≤ q.toNat ∧ q.toNat < 0x2100000 + 8 at hq
      change 0x37b040 ≤ q.toNat ∧ q.toNat < 0x37b040 + 264 at h
      omega
    · intro q hq
      change 0x3000000 - 0 ≤ q.toNat ∧ q.toNat < 0x3000000 at hq
      omega
    · intro q hq
      change (0x2000038 ≤ q.toNat ∧ q.toNat < 0x2000038 + 2552) ∨
        (0x2010000 ≤ q.toNat ∧ q.toNat < 0x2010000 + 8) ∨
        (0x2000078 ≤ q.toNat ∧ q.toNat < 0x2000078 + 40) ∨
        (0x2020000 ≤ q.toNat ∧ q.toNat < 0x2020000 + 8) at hq
      exact ((samplePerm) q (by omega)).1
    · intro q hq
      change 0x2100000 ≤ q.toNat ∧ q.toNat < 0x2100000 + 8 at hq
      exact (samplePerm) q (by omega)


end Lantern.Proofs.ARM64.lantern_viable_leaf

namespace Lantern.ARM64.lantern_viable_leaf

abbrev machine := Lantern.Proofs.ARM64.lantern_viable_leaf.machine
abbrev stepBound := Lantern.Proofs.ARM64.lantern_viable_leaf.stepBound

theorem equal : Lantern.Reference.ViableLeaf.spec.Equal .arm64 stepBound machine :=
  Lantern.Proofs.ARM64.lantern_viable_leaf.equal

theorem publicTrace : Lantern.Reference.ViableLeaf.spec.PublicTrace machine :=
  Lantern.Proofs.ARM64.lantern_viable_leaf.publicTrace

theorem nonVacuity : ∃ e m a, Lantern.Reference.ViableLeaf.spec.entry m a ∧ machine.admissible e m a :=
  Lantern.Proofs.ARM64.lantern_viable_leaf.nonVacuity

theorem controlTrace : Lantern.Proofs.ARM64.lantern_viable_leaf.ControlTrace :=
  Lantern.Proofs.ARM64.lantern_viable_leaf.controlTrace

end Lantern.ARM64.lantern_viable_leaf
