import LanternProofs.ARM64.lantern_seen_size.TailOps
import LanternProofs.ARM64.lantern_store_size.Execution
import LanternReference.GetMaxPayloadGasLimit
import LanternProofs.CheckpointIs
import LanternModels.ARM64.lantern_checkpoint_isImage
import LanternProofs.ARM64.lantern_app_store_slot.Loop

namespace Lantern.Proofs.ARM64.lantern_checkpoint_is

open Arm64 Lantern.Contract Lantern.Models Lantern.Models.ARM64
open Lantern.Reference Lantern.Reference.CheckpointIs
open Lantern.Proofs.ARM64.Contract Lantern.Proofs.ARM64.Helpers Lantern.Proofs.ARM64.Helpers.Mem
open Lantern.Proofs.ARM64.lantern_app_store_slot
  (r get put load movZ regOp retInst event loadStep movZStep immOp subResult cmpStep subC subZ addRegStep subRegStep retStep
    getPutSame getPutOther getNext getPc pcAt advancePcAt pcForward)

set_option linter.unusedSimpArgs false
set_option maxHeartbeats 2400000
set_option maxRecDepth 6144

private abbrev contract := spec


abbrev stepBound (_m : Lantern.Reference.Memory) (a : Args) := 8*a.size+28

def words (p : Shape) := match p with
  | .mainnet => lantern_checkpoint_is.words0
  | .mainnetG => lantern_checkpoint_is.words0
  | .minimal => lantern_checkpoint_is.words1
  | .minimalG => lantern_checkpoint_is.words1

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

def instrs (p : Shape) : Array Instr :=
  #[field 9 2 0,scale p,limit p,branch,field 4 0 264,regOp .ADD (r 4) (r 0) (r 4),
    field 1 1 0,movZ 8 (BitVec.ofNat 16 p.bytes),nodeAddr,field 6 5 64,
    regOp .SUBS .xzr (r 6) (r 10),.bCond .LS 32,field 1 5 80,testLast,.bCond .NE (-24),
    movZ 0 33,retInst,movZ 0 4,retInst,field 4 5 0,field 6 2 8,xorWord 4,
    field 7 5 8,field 6 2 16,xorWord 7,mergeWord,field 7 5 16,field 6 2 24,xorWord 7,
    mergeWord,field 7 5 24,field 6 2 32,xorWord 7,mergeWord,compareZero,setFlag,
    publish 4 0,movZ 0 0,retInst]

theorem decoded (p : Shape) (i : Fin 39) : decode (words p)[i.val]! = some (instrs p)[i.val]! := by
  cases p <;> decide +revert

def program (e : Env) (p : Shape) : Program := .ofWords e.base (words p).toList

structure Image (e : Env) (p : Shape) : Prop where
  offset : e.entryOffset = 0
  size : e.textBytes = 156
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

private theorem codeAfterStore {e : Env} {p : Shape} (h : Image e p) {mem : Arm64.Memory} {out : Nat}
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

private theorem uintRead (e : Env) {m : Lantern.Reference.Memory} {a : Args}
    (ha : admitted e m a) (p : Nat) : e.state.mem.read64 (addr p) = addr (u64At m p) := by
  apply BitVec.eq_of_toNat_eq
  rw [read64_toNat_eq_u64At _ _ ha.2.memory, BitVec.toNat_ofNat,
    Nat.mod_eq_of_lt (SeenSize.u64At_lt m p)]

private abbrev Fragment (e : Env) (s t : State) (ev : Event) : Prop :=
  ∀ f events, DWalk e.prog e.mkEvent 0 t f events → DWalk e.prog e.mkEvent 0 s f (ev :: events)

private theorem one {e : Env} {s t : State} {ev : Event} {i : Fin 39}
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
    (hi : i < 39) (op : (instrs a.shape)[i]! = field dst base (addr off))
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
    (hi : i < 39) (op : Instr) (hw : (instrs a.shape)[i]! = op)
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
    (k src off p n : Nat) (small : k < 39) (pc : b.pc = pcAt e k)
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
    (he : Entry m a) (ha : admitted e m a) (b : State) (h : Ready e a 15 b)
    (noneEq : ref m a = (33,none)) : Runs e m a b [quiet e 15, quiet e 16] := by
  have pc := h.pc
  have loaded : e.prog.CodeLoaded b.mem := h.mem.symm ▸ ha.2.loaded
  let d := (put b 0 33).advancePC
  let f := d.setPC (ret e)
  have pd : d.pc = pcAt e 16 := advancePcAt (s := put b 0 33) pc
  have saved (k : Nat) (lo : 18 ≤ k) (up : k ≤ 30) : get d k = get e.state k := by
    have same : get b k = get b k := rfl
    simp only [d,getNext,getPutOther _ _ _ _ (apartReg lo up (by decide : 0 < 18)),same]
    exact h.saved k lo up
  have last : e.prog.evalInst retInst d = f := by
    rw [retStep,saved 30 (by decide) (by decide)]
    rfl
  have fetched := fetch (s := d) (i := ⟨16,by decide⟩) ha.1 loaded pd
  change _ = some retInst at fetched
  have done := DWalk.last (s := d) (prog := e.prog) (mkEv := e.mkEvent) h.running
    fetched (by rfl) (by rw [last]; exact h.running)
  have obs : e.mkEvent retInst d = quiet e 16 := by
    rw [ha.1.mkEvent]
    exact Event.mk.injEq .. |>.mpr ⟨pd,h.sp,rfl,rfl⟩
  rw [last,obs] at done

  have third : Fragment e b d (quiet e 15) :=
    one (s := b) (i := ⟨15,by decide⟩) ha.1 loaded h.running pc rfl rfl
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
    (he : Entry m a) (ha : admitted e m a) (b : State) (h : Ready e a 17 b)
    (noneEq : ref m a = (4,none)) : Runs e m a b [quiet e 17, quiet e 18] := by
  have pc := h.pc
  have loaded : e.prog.CodeLoaded b.mem := h.mem.symm ▸ ha.2.loaded
  let d := (put b 0 4).advancePC
  let f := d.setPC (ret e)
  have pd : d.pc = pcAt e 18 := advancePcAt (s := put b 0 4) pc
  have saved (k : Nat) (lo : 18 ≤ k) (up : k ≤ 30) : get d k = get e.state k := by
    have same : get b k = get b k := rfl
    simp only [d,getNext,getPutOther _ _ _ _ (apartReg lo up (by decide : 0 < 18)),same]
    exact h.saved k lo up
  have last : e.prog.evalInst retInst d = f := by
    rw [retStep,saved 30 (by decide) (by decide)]
    rfl
  have fetched := fetch (s := d) (i := ⟨18,by decide⟩) ha.1 loaded pd
  change _ = some retInst at fetched
  have done := DWalk.last (s := d) (prog := e.prog) (mkEv := e.mkEvent) h.running
    fetched (by rfl) (by rw [last]; exact h.running)
  have obs : e.mkEvent retInst d = quiet e 18 := by
    rw [ha.1.mkEvent]
    exact Event.mk.injEq .. |>.mpr ⟨pd,h.sp,rfl,rfl⟩
  rw [last,obs] at done

  have third : Fragment e b d (quiet e 17) :=
    one (s := b) (i := ⟨17,by decide⟩) ha.1 loaded h.running pc rfl rfl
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
  [readLog e 19 (row a i),readLog e 20 (a.slot+8),quiet e 21,
    readLog e 22 (row a i+8),readLog e 23 (a.slot+16),quiet e 24,quiet e 25,
    readLog e 26 (row a i+16),readLog e 27 (a.slot+24),quiet e 28,quiet e 29,
    readLog e 30 (row a i+24),readLog e 31 (a.slot+32),quiet e 32,quiet e 33,
    quiet e 34,quiet e 35,writeLog e 36 a.out,quiet e 37,quiet e 38]

private theorem publishFlag {e : Env} {a : Args} {m : Lantern.Reference.Memory}
    (he : Entry m a) (ha : admitted e m a) (b : State) (h : Ready e a 36 b)
    (i : Nat) (val : get b 4 = addr (matchesRoot m a i))
    (hit : ref m a = (0,some (matchesRoot m a i))) :
    Runs e m a b [writeLog e 36 a.out,quiet e 37,quiet e 38] := by
  have loaded : e.prog.CodeLoaded b.mem := h.mem.symm ▸ ha.2.loaded
  have perm (q) (w : Writable a q) : b.mem.canWrite q 1 = true := by
    rw [h.mem]; exact (ha.2.writePerm q w).2
  obtain ⟨st1,loaded2,w⟩ := emit ha loaded h.running h.sp 36 4 0 a.out (matchesRoot m a i)
    (by decide) h.pc rfl ((BitVec.add_zero _).trans h.out) val
    (by have := flagBound m a i; omega) he.outFits perm (fun _ w => w)
  let c := (b.setMem (b.mem.write64 (addr a.out) (addr (matchesRoot m a i)))).advancePC
  have pc : c.pc = pcAt e 37 := advancePcAt (s := b.setMem _) h.pc
  let d := (put c 0 0).advancePC
  let f := d.setPC (ret e)
  have pd : d.pc = pcAt e 38 := advancePcAt (s := put c 0 0) pc
  have saved (k : Nat) (lo : 18 ≤ k) (up : k ≤ 30) : get d k = get e.state k := by
    have same : get c k = get b k := rfl
    simp only [d,getNext,getPutOther _ _ _ _ (apartReg lo up (by decide : 0 < 18)),same]
    exact h.saved k lo up
  have last : e.prog.evalInst retInst d = f := by
    rw [retStep,saved 30 (by decide) (by decide)]
    rfl
  have fetched := fetch (s := d) (i := ⟨38,by decide⟩) ha.1 loaded2 pd
  change _ = some retInst at fetched
  have done := DWalk.last (s := d) (prog := e.prog) (mkEv := e.mkEvent) h.running
    fetched (by rfl) (by rw [last]; exact h.running)
  have obs : e.mkEvent retInst d = quiet e 38 := by
    rw [ha.1.mkEvent]
    exact Event.mk.injEq .. |>.mpr ⟨pd,h.sp,rfl,rfl⟩
  rw [last,obs] at done

  have third : Fragment e c d (quiet e 37) :=
    one (s := c) (i := ⟨37,by decide⟩) ha.1 loaded2 h.running pc rfl rfl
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


private theorem finish {e : Env} {a : Args} {m : Lantern.Reference.Memory}
    (he : Entry m a) (ha : admitted e m a) (s19 : State) (H19 : Ready e a 19 s19)
    (i : Nat) (live : i < a.size) (ptr : get s19 5 = addr (row a i)) (cp : get s19 2 = addr a.slot)
    (hit : ref m a = (0,some (matchesRoot m a i))) : Runs e m a s19 (finishLog e a i) := by
  have fit := bounds he live
  obtain ⟨s20,eq19⟩ : ∃ s, s = (put s19 4 (addr (u64At m (row a i+0)))).advancePC := ⟨_,rfl⟩
  obtain ⟨step19,H20⟩ := readStep ha (s := s19) H19 4 5 0 (row a i+0)
    (by decide) (by decide) rfl (by rw [ptr,← BitVec.ofNat_add])
    (fun _ hj => by rw [row,Nat.add_assoc];exact Or.inl (addr_within_sub he.storeFit (by omega : (offset a i+0)+8 ≤ a.extent) hj))
  rw [← eq19] at step19 H20
  have v20_4 : get s20 4 = addr (u64At m (row a i+0)) := by rw [eq19,getNext,getPutSame _ _ _ (by decide)]
  have v20_5 : get s20 5 = addr (row a i) := by rw [eq19,getNext,getPutOther _ _ _ _ (by decide),ptr]
  have v20_2 : get s20 2 = addr a.slot := by rw [eq19,getNext,getPutOther _ _ _ _ (by decide),cp]
  obtain ⟨s21,eq20⟩ : ∃ s, s = (put s20 6 (addr (u64At m (a.slot+8)))).advancePC := ⟨_,rfl⟩
  obtain ⟨step20,H21⟩ := readStep ha (s := s20) H20 6 2 8 (a.slot+8)
    (by decide) (by decide) rfl (by rw [v20_2,← BitVec.ofNat_add])
    (fun _ hj => Or.inr (Or.inr (addr_within_sub he.slotFit (by decide : 8+8 ≤ 40) hj)))
  rw [← eq20] at step20 H21
  have v21_6 : get s21 6 = addr (u64At m (a.slot+8)) := by rw [eq20,getNext,getPutSame _ _ _ (by decide)]
  have v21_4 : get s21 4 = addr (u64At m (row a i+0)) := by rw [eq20,getNext,getPutOther _ _ _ _ (by decide),v20_4]
  have v21_5 : get s21 5 = addr (row a i) := by rw [eq20,getNext,getPutOther _ _ _ _ (by decide),v20_5]
  have v21_2 : get s21 2 = addr a.slot := by rw [eq20,getNext,getPutOther _ _ _ _ (by decide),v20_2]
  obtain ⟨s22,eq21⟩ : ∃ s, s = (put s21 4 (diff m a i 0)).advancePC := ⟨_,rfl⟩
  obtain ⟨step21,H22⟩ := logicalStep ha (s := s21) H21 4 (diff m a i 0)
    (by decide) (by decide) (xorWord 4) rfl (by rw [xorStep,v21_4,v21_6];rfl)
    (Event.mk.injEq .. |>.mpr ⟨H21.pc,H21.sp,rfl,rfl⟩) rfl rfl
  rw [← eq21] at step21 H22
  have v22_4 : get s22 4 = diff m a i 0 := by rw [eq21,getNext,getPutSame _ _ _ (by decide)]
  have v22_5 : get s22 5 = addr (row a i) := by rw [eq21,getNext,getPutOther _ _ _ _ (by decide),v21_5]
  have v22_2 : get s22 2 = addr a.slot := by rw [eq21,getNext,getPutOther _ _ _ _ (by decide),v21_2]
  obtain ⟨s23,eq22⟩ : ∃ s, s = (put s22 7 (addr (u64At m (row a i+8)))).advancePC := ⟨_,rfl⟩
  obtain ⟨step22,H23⟩ := readStep ha (s := s22) H22 7 5 8 (row a i+8)
    (by decide) (by decide) rfl (by rw [v22_5,← BitVec.ofNat_add])
    (fun _ hj => by rw [row,Nat.add_assoc];exact Or.inl (addr_within_sub he.storeFit (by omega : (offset a i+8)+8 ≤ a.extent) hj))
  rw [← eq22] at step22 H23
  have v23_7 : get s23 7 = addr (u64At m (row a i+8)) := by rw [eq22,getNext,getPutSame _ _ _ (by decide)]
  have v23_4 : get s23 4 = diff m a i 0 := by rw [eq22,getNext,getPutOther _ _ _ _ (by decide),v22_4]
  have v23_5 : get s23 5 = addr (row a i) := by rw [eq22,getNext,getPutOther _ _ _ _ (by decide),v22_5]
  have v23_2 : get s23 2 = addr a.slot := by rw [eq22,getNext,getPutOther _ _ _ _ (by decide),v22_2]
  obtain ⟨s24,eq23⟩ : ∃ s, s = (put s23 6 (addr (u64At m (a.slot+16)))).advancePC := ⟨_,rfl⟩
  obtain ⟨step23,H24⟩ := readStep ha (s := s23) H23 6 2 16 (a.slot+16)
    (by decide) (by decide) rfl (by rw [v23_2,← BitVec.ofNat_add])
    (fun _ hj => Or.inr (Or.inr (addr_within_sub he.slotFit (by decide : 16+8 ≤ 40) hj)))
  rw [← eq23] at step23 H24
  have v24_6 : get s24 6 = addr (u64At m (a.slot+16)) := by rw [eq23,getNext,getPutSame _ _ _ (by decide)]
  have v24_4 : get s24 4 = diff m a i 0 := by rw [eq23,getNext,getPutOther _ _ _ _ (by decide),v23_4]
  have v24_7 : get s24 7 = addr (u64At m (row a i+8)) := by rw [eq23,getNext,getPutOther _ _ _ _ (by decide),v23_7]
  have v24_5 : get s24 5 = addr (row a i) := by rw [eq23,getNext,getPutOther _ _ _ _ (by decide),v23_5]
  have v24_2 : get s24 2 = addr a.slot := by rw [eq23,getNext,getPutOther _ _ _ _ (by decide),v23_2]
  obtain ⟨s25,eq24⟩ : ∃ s, s = (put s24 7 (diff m a i 8)).advancePC := ⟨_,rfl⟩
  obtain ⟨step24,H25⟩ := logicalStep ha (s := s24) H24 7 (diff m a i 8)
    (by decide) (by decide) (xorWord 7) rfl (by rw [xorStep,v24_7,v24_6];rfl)
    (Event.mk.injEq .. |>.mpr ⟨H24.pc,H24.sp,rfl,rfl⟩) rfl rfl
  rw [← eq24] at step24 H25
  have v25_7 : get s25 7 = diff m a i 8 := by rw [eq24,getNext,getPutSame _ _ _ (by decide)]
  have v25_4 : get s25 4 = diff m a i 0 := by rw [eq24,getNext,getPutOther _ _ _ _ (by decide),v24_4]
  have v25_5 : get s25 5 = addr (row a i) := by rw [eq24,getNext,getPutOther _ _ _ _ (by decide),v24_5]
  have v25_2 : get s25 2 = addr a.slot := by rw [eq24,getNext,getPutOther _ _ _ _ (by decide),v24_2]
  obtain ⟨s26,eq25⟩ : ∃ s, s = (put s25 4 ((diff m a i 0 ||| diff m a i 8))).advancePC := ⟨_,rfl⟩
  obtain ⟨step25,H26⟩ := logicalStep ha (s := s25) H25 4 ((diff m a i 0 ||| diff m a i 8))
    (by decide) (by decide) (mergeWord) rfl (by rw [mergeStep,v25_4,v25_7])
    (Event.mk.injEq .. |>.mpr ⟨H25.pc,H25.sp,rfl,rfl⟩) rfl rfl
  rw [← eq25] at step25 H26
  have v26_4 : get s26 4 = (diff m a i 0 ||| diff m a i 8) := by rw [eq25,getNext,getPutSame _ _ _ (by decide)]
  have v26_5 : get s26 5 = addr (row a i) := by rw [eq25,getNext,getPutOther _ _ _ _ (by decide),v25_5]
  have v26_2 : get s26 2 = addr a.slot := by rw [eq25,getNext,getPutOther _ _ _ _ (by decide),v25_2]
  obtain ⟨s27,eq26⟩ : ∃ s, s = (put s26 7 (addr (u64At m (row a i+16)))).advancePC := ⟨_,rfl⟩
  obtain ⟨step26,H27⟩ := readStep ha (s := s26) H26 7 5 16 (row a i+16)
    (by decide) (by decide) rfl (by rw [v26_5,← BitVec.ofNat_add])
    (fun _ hj => by rw [row,Nat.add_assoc];exact Or.inl (addr_within_sub he.storeFit (by omega : (offset a i+16)+8 ≤ a.extent) hj))
  rw [← eq26] at step26 H27
  have v27_7 : get s27 7 = addr (u64At m (row a i+16)) := by rw [eq26,getNext,getPutSame _ _ _ (by decide)]
  have v27_4 : get s27 4 = (diff m a i 0 ||| diff m a i 8) := by rw [eq26,getNext,getPutOther _ _ _ _ (by decide),v26_4]
  have v27_5 : get s27 5 = addr (row a i) := by rw [eq26,getNext,getPutOther _ _ _ _ (by decide),v26_5]
  have v27_2 : get s27 2 = addr a.slot := by rw [eq26,getNext,getPutOther _ _ _ _ (by decide),v26_2]
  obtain ⟨s28,eq27⟩ : ∃ s, s = (put s27 6 (addr (u64At m (a.slot+24)))).advancePC := ⟨_,rfl⟩
  obtain ⟨step27,H28⟩ := readStep ha (s := s27) H27 6 2 24 (a.slot+24)
    (by decide) (by decide) rfl (by rw [v27_2,← BitVec.ofNat_add])
    (fun _ hj => Or.inr (Or.inr (addr_within_sub he.slotFit (by decide : 24+8 ≤ 40) hj)))
  rw [← eq27] at step27 H28
  have v28_6 : get s28 6 = addr (u64At m (a.slot+24)) := by rw [eq27,getNext,getPutSame _ _ _ (by decide)]
  have v28_4 : get s28 4 = (diff m a i 0 ||| diff m a i 8) := by rw [eq27,getNext,getPutOther _ _ _ _ (by decide),v27_4]
  have v28_7 : get s28 7 = addr (u64At m (row a i+16)) := by rw [eq27,getNext,getPutOther _ _ _ _ (by decide),v27_7]
  have v28_5 : get s28 5 = addr (row a i) := by rw [eq27,getNext,getPutOther _ _ _ _ (by decide),v27_5]
  have v28_2 : get s28 2 = addr a.slot := by rw [eq27,getNext,getPutOther _ _ _ _ (by decide),v27_2]
  obtain ⟨s29,eq28⟩ : ∃ s, s = (put s28 7 (diff m a i 16)).advancePC := ⟨_,rfl⟩
  obtain ⟨step28,H29⟩ := logicalStep ha (s := s28) H28 7 (diff m a i 16)
    (by decide) (by decide) (xorWord 7) rfl (by rw [xorStep,v28_7,v28_6];rfl)
    (Event.mk.injEq .. |>.mpr ⟨H28.pc,H28.sp,rfl,rfl⟩) rfl rfl
  rw [← eq28] at step28 H29
  have v29_7 : get s29 7 = diff m a i 16 := by rw [eq28,getNext,getPutSame _ _ _ (by decide)]
  have v29_4 : get s29 4 = (diff m a i 0 ||| diff m a i 8) := by rw [eq28,getNext,getPutOther _ _ _ _ (by decide),v28_4]
  have v29_5 : get s29 5 = addr (row a i) := by rw [eq28,getNext,getPutOther _ _ _ _ (by decide),v28_5]
  have v29_2 : get s29 2 = addr a.slot := by rw [eq28,getNext,getPutOther _ _ _ _ (by decide),v28_2]
  obtain ⟨s30,eq29⟩ : ∃ s, s = (put s29 4 (((diff m a i 0 ||| diff m a i 8) ||| diff m a i 16))).advancePC := ⟨_,rfl⟩
  obtain ⟨step29,H30⟩ := logicalStep ha (s := s29) H29 4 (((diff m a i 0 ||| diff m a i 8) ||| diff m a i 16))
    (by decide) (by decide) (mergeWord) rfl (by rw [mergeStep,v29_4,v29_7])
    (Event.mk.injEq .. |>.mpr ⟨H29.pc,H29.sp,rfl,rfl⟩) rfl rfl
  rw [← eq29] at step29 H30
  have v30_4 : get s30 4 = ((diff m a i 0 ||| diff m a i 8) ||| diff m a i 16) := by rw [eq29,getNext,getPutSame _ _ _ (by decide)]
  have v30_5 : get s30 5 = addr (row a i) := by rw [eq29,getNext,getPutOther _ _ _ _ (by decide),v29_5]
  have v30_2 : get s30 2 = addr a.slot := by rw [eq29,getNext,getPutOther _ _ _ _ (by decide),v29_2]
  obtain ⟨s31,eq30⟩ : ∃ s, s = (put s30 7 (addr (u64At m (row a i+24)))).advancePC := ⟨_,rfl⟩
  obtain ⟨step30,H31⟩ := readStep ha (s := s30) H30 7 5 24 (row a i+24)
    (by decide) (by decide) rfl (by rw [v30_5,← BitVec.ofNat_add])
    (fun _ hj => by rw [row,Nat.add_assoc];exact Or.inl (addr_within_sub he.storeFit (by omega : (offset a i+24)+8 ≤ a.extent) hj))
  rw [← eq30] at step30 H31
  have v31_7 : get s31 7 = addr (u64At m (row a i+24)) := by rw [eq30,getNext,getPutSame _ _ _ (by decide)]
  have v31_4 : get s31 4 = ((diff m a i 0 ||| diff m a i 8) ||| diff m a i 16) := by rw [eq30,getNext,getPutOther _ _ _ _ (by decide),v30_4]
  have v31_2 : get s31 2 = addr a.slot := by rw [eq30,getNext,getPutOther _ _ _ _ (by decide),v30_2]
  obtain ⟨s32,eq31⟩ : ∃ s, s = (put s31 6 (addr (u64At m (a.slot+32)))).advancePC := ⟨_,rfl⟩
  obtain ⟨step31,H32⟩ := readStep ha (s := s31) H31 6 2 32 (a.slot+32)
    (by decide) (by decide) rfl (by rw [v31_2,← BitVec.ofNat_add])
    (fun _ hj => Or.inr (Or.inr (addr_within_sub he.slotFit (by decide : 32+8 ≤ 40) hj)))
  rw [← eq31] at step31 H32
  have v32_6 : get s32 6 = addr (u64At m (a.slot+32)) := by rw [eq31,getNext,getPutSame _ _ _ (by decide)]
  have v32_4 : get s32 4 = ((diff m a i 0 ||| diff m a i 8) ||| diff m a i 16) := by rw [eq31,getNext,getPutOther _ _ _ _ (by decide),v31_4]
  have v32_7 : get s32 7 = addr (u64At m (row a i+24)) := by rw [eq31,getNext,getPutOther _ _ _ _ (by decide),v31_7]
  obtain ⟨s33,eq32⟩ : ∃ s, s = (put s32 7 (diff m a i 24)).advancePC := ⟨_,rfl⟩
  obtain ⟨step32,H33⟩ := logicalStep ha (s := s32) H32 7 (diff m a i 24)
    (by decide) (by decide) (xorWord 7) rfl (by rw [xorStep,v32_7,v32_6];rfl)
    (Event.mk.injEq .. |>.mpr ⟨H32.pc,H32.sp,rfl,rfl⟩) rfl rfl
  rw [← eq32] at step32 H33
  have v33_7 : get s33 7 = diff m a i 24 := by rw [eq32,getNext,getPutSame _ _ _ (by decide)]
  have v33_4 : get s33 4 = ((diff m a i 0 ||| diff m a i 8) ||| diff m a i 16) := by rw [eq32,getNext,getPutOther _ _ _ _ (by decide),v32_4]
  obtain ⟨s34,eq33⟩ : ∃ s, s = (put s33 4 ((((diff m a i 0 ||| diff m a i 8) ||| diff m a i 16) ||| diff m a i 24))).advancePC := ⟨_,rfl⟩
  obtain ⟨step33,H34⟩ := logicalStep ha (s := s33) H33 4 ((((diff m a i 0 ||| diff m a i 8) ||| diff m a i 16) ||| diff m a i 24))
    (by decide) (by decide) (mergeWord) rfl (by rw [mergeStep,v33_4,v33_7])
    (Event.mk.injEq .. |>.mpr ⟨H33.pc,H33.sp,rfl,rfl⟩) rfl rfl
  rw [← eq33] at step33 H34
  have v34_4 : get s34 4 = (((diff m a i 0 ||| diff m a i 8) ||| diff m a i 16) ||| diff m a i 24) := by rw [eq33,getNext,getPutSame _ _ _ (by decide)]

  let s35 := (s34.setPState (AddWithCarry64 (get s34 4) (~~~0) true).2).advancePC
  have step34 : Fragment e s34 s35 (quiet e 34) :=
    one (s := s34) (i := ⟨34,by decide⟩) ha.1 (H34.mem.symm ▸ ha.2.loaded) H34.running H34.pc
      rfl rfl rfl (Event.mk.injEq .. |>.mpr ⟨H34.pc,H34.sp,rfl,rfl⟩)
  have H35 : Ready e a 35 s35 := H34.flags _
  have check : e.prog.evalInst setFlag s35 = (put s35 4 (addr (matchesRoot m a i))).advancePC := by
    have h : get s34 4 = mask m a i := v34_4
    exact (flagStep e.prog s34).trans (congrArg (fun x => (put s35 4 x).advancePC)
      (by rw [h]; exact flag ..))
  obtain ⟨step35,H36⟩ := logicalStep ha (s := s35) H35 4 (addr (matchesRoot m a i))
    (by decide) (by decide) setFlag rfl check (Event.mk.injEq .. |>.mpr ⟨H35.pc,H35.sp,rfl,rfl⟩) rfl rfl
  obtain ⟨f,done,post⟩ := publishFlag he ha _ H36 i (by rw [getNext,getPutSame _ _ _ (by decide)]) hit
  exact ⟨f,step19 _ _ (step20 _ _ (step21 _ _ (step22 _ _ (step23 _ _ (step24 _ _ (step25 _ _ (step26 _ _ (step27 _ _ (step28 _ _ (step29 _ _ (step30 _ _ (step31 _ _ (step32 _ _ (step33 _ _ (step34 _ _ (step35 _ _ (done))))))))))))))))),post⟩


def missLog (e : Env) := [quiet e 15, quiet e 16]

def walkLogRest (e : Env) (m : Lantern.Reference.Memory) (a : Args) (i : Nat) (tail : List Event) :=
  readLog e 12 (row a i+80) :: quiet e 13 :: quiet e 14 ::
      (if parent m a i = missing then missLog e else tail)

def walkLog (e : Env) (m : Lantern.Reference.Memory) (a : Args) : Nat → Nat → List Event
  | 0, _ => []
  | fuel+1, i => quiet e 8 :: readLog e 9 (row a i+64) :: quiet e 10 ::
      quiet e 11 :: (if height m a i ≤ scaled m a then finishLog e a i
      else walkLogRest e m a i (walkLog e m a fuel (parent m a i)))

def footprint (e : Env) (m : Lantern.Reference.Memory) (a : Args) :=
  readLog e 0 a.slot :: quiet e 1 :: quiet e 2 :: quiet e 3 ::
    (if high m a ≠ 0 then [quiet e 17,quiet e 18] else
     readLog e 4 (a.store+264) :: quiet e 5 :: readLog e 6 a.node :: quiet e 7 ::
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
  ∀ s, Ready e a 8 s →
    get s 1 = addr i → get s 2 = addr a.slot → get s 10 = addr (scaled m a) →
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
    (go : parent m a i ≠ missing → Chain e m a fuel (parent m a i))
    (bad : parent m a i = missing → ref m a = (33,none))
    (s12 : State) (H12 : Ready e a 12 s12) (ptr : get s12 5 = addr (row a i))
    (slot : get s12 10 = addr (scaled m a)) (base : get s12 4 = addr (a.store+start))
    (strideReg : get s12 8 = addr a.shape.bytes)
    (status : get s12 2 = addr a.slot) :
    Runs e m a s12 (walkLogRest e m a i (walkLog e m a fuel (parent m a i))) := by
  have fit := bounds he live
  unfold walkLogRest
  let s13 := (put s12 1 (addr (u64At m (row a i+80)))).advancePC
  obtain ⟨step12,H13⟩ := readStep ha (s := s12) H12 1 5 80 (row a i+80)
    (by decide) (by decide) rfl (by rw [ptr,← BitVec.ofNat_add])
    (fun _ hj => by rw [row,Nat.add_assoc];exact Or.inl (addr_within_sub he.storeFit (by omega : (offset a i+80)+8 ≤ a.extent) hj))
  let s14 := (s13.setPState (AddWithCarry64 (addr (parent m a i)) 1#64 false).2).advancePC
  have step13 : Fragment e s13 s14 (quiet e 13) :=
    one (s := s13) (i := ⟨13,by decide⟩) ha.1 (H13.mem.symm ▸ ha.2.loaded) H13.running H13.pc
      rfl rfl (by
        change e.prog.evalInst testLast s13 = _
        rw [testLastStep]
        simp (config := {decide := true}) only [s13, getPc, getPS, getNext, getPutSame, getPutOther, s14, parent])
      (Event.mk.injEq .. |>.mpr ⟨H13.pc,H13.sp,rfl,rfl⟩)
  have H14 : Ready e a 14 s14 := H13.flags _
  have step14 : Fragment e s14 (e.prog.evalInst (.bCond .NE (-24)) s14) (quiet e 14) :=
    one (s := s14) (i := ⟨14,by decide⟩) ha.1 (H14.mem.symm ▸ ha.2.loaded) H14.running H14.pc
      rfl rfl rfl (Event.mk.injEq .. |>.mpr ⟨H14.pc,H14.sp,rfl,rfl⟩)
  have br : e.prog.evalInst (.bCond .NE (-24)) s14 =
      if parent m a i ≠ missing then s14.setPC (s14.pc+(-24)) else s14.advancePC := by
    change (if ConditionHolds .NE (AddWithCarry64 (addr (parent m a i)) 1#64 false).2 then
      s14.setPC (s14.pc+(-24)) else s14.advancePC) = _
    simp only [isPresent,decide_eq_true_eq,ne_eq,parentEq]
  rw [br] at step14
  by_cases lost : parent m a i = missing
  case pos =>
    rw [ite_eq_right (fun h => h lost)] at step14
    simp only [ite_eq_left lost]
    obtain ⟨f,walk,post⟩ := err33 he ha _ H14.follow (bad lost)
    exact ⟨f,step12 _ _ (step13 _ _ (step14 _ _ (walk))),post⟩

  rw [ite_eq_left lost] at step14
  simp only [ite_eq_right lost]
  have H8 : Ready e a 8 (s14.setPC (s14.pc+(-24))) := H14.jump (-24) (by decide)
  obtain ⟨f,walk,post⟩ := go lost _ H8
      (by simp (config := {decide := true}) only [s14, s13, getPc, getPS, getNext, getPutSame, getPutOther, slot, base, strideReg, status, parent] <;> rfl)
      (by simp (config := {decide := true}) only [s14, s13, getPc, getPS, getNext, getPutSame, getPutOther, slot, base, strideReg, status, parent] <;> rfl)
      (by simp (config := {decide := true}) only [s14, s13, getPc, getPS, getNext, getPutSame, getPutOther, slot, base, strideReg, status, parent] <;> rfl)
      (by simp (config := {decide := true}) only [s14, s13, getPc, getPS, getNext, getPutSame, getPutOther, slot, base, strideReg, status, parent] <;> rfl)
      (by simp (config := {decide := true}) only [s14, s13, getPc, getPS, getNext, getPutSame, getPutOther, slot, base, strideReg, status, parent] <;> rfl)
  exact ⟨f,step12 _ _ (step13 _ _ (step14 _ _ (walk))),post⟩

private theorem inspect {e : Env} {m : Lantern.Reference.Memory} {a : Args}
    (ok : high m a = 0) (he : Entry m a) (ha : admitted e m a) (fuel i : Nat) (live : i < a.size)
    (correct : answer m a = walk m a (fuel+1) i)
    (go : ¬ height m a i ≤ scaled m a → parent m a i ≠ missing →
      Chain e m a fuel (parent m a i)) : Chain e m a (fuel+1) i := by
  intro s8 H8 idx status slot base strideReg
  have fit := bounds he live
  rw [walk] at correct
  rw [walkLog]
  let s9 := (put s8 5 (addr (row a i))).advancePC
  obtain ⟨step8,H9⟩ := logicalStep ha (s := s8) H8 5 (addr (row a i))
    (by decide) (by decide) (nodeAddr) rfl (by
      change (put s8 5 (get s8 4 + get s8 1 * get s8 8)).advancePC = _
      rw [base,idx,strideReg,rowAddr])
    (Event.mk.injEq .. |>.mpr ⟨H8.pc,H8.sp,rfl,rfl⟩) rfl rfl
  let s10 := (put s9 6 (addr (u64At m (row a i+64)))).advancePC
  obtain ⟨step9,H10⟩ := readStep ha (s := s9) H9 6 5 64 (row a i+64)
    (by decide) (by decide) rfl (by simp (config := {decide := true}) only [s9, getPc, getPS, getNext, getPutSame, getPutOther, ← BitVec.ofNat_add])
    (fun _ hj => by rw [row,Nat.add_assoc];exact Or.inl (addr_within_sub he.storeFit (by omega : (offset a i+64)+8 ≤ a.extent) hj))
  let s11 := (s10.setPState (AddWithCarry64 (addr (height m a i)) (~~~(addr (scaled m a))) true).2).advancePC
  have step10 : Fragment e s10 s11 (quiet e 10) :=
    one (s := s10) (i := ⟨10,by decide⟩) ha.1 (H10.mem.symm ▸ ha.2.loaded) H10.running H10.pc
      rfl rfl (by
        change e.prog.evalInst (regOp .SUBS .xzr (r 6) (r 10)) s10 = _
        rw [cmpStep]
        simp (config := {decide := true}) only [s10, s9, getPc, getPS, getNext, getPutSame, getPutOther, s11, height, slot])
      (Event.mk.injEq .. |>.mpr ⟨H10.pc,H10.sp,rfl,rfl⟩)
  have H11 : Ready e a 11 s11 := H10.flags _
  have step11 : Fragment e s11 (e.prog.evalInst (.bCond .LS 32) s11) (quiet e 11) :=
    one (s := s11) (i := ⟨11,by decide⟩) ha.1 (H11.mem.symm ▸ ha.2.loaded) H11.running H11.pc
      rfl rfl rfl (Event.mk.injEq .. |>.mpr ⟨H11.pc,H11.sp,rfl,rfl⟩)
  have br : e.prog.evalInst (.bCond .LS 32) s11 =
      if height m a i ≤ scaled m a then s11.setPC (s11.pc+32) else s11.advancePC := by
    change (if ConditionHolds .LS (AddWithCarry64 (addr (height m a i)) (~~~(addr (scaled m a))) true).2 then
      s11.setPC (s11.pc+32) else s11.advancePC) = _
    simp only [condLS,decide_eq_true_eq,height,word,BitVec.toNat_ofNat,Nat.mod_eq_of_lt (CheckpointBlock.lowLt ok),Nat.mod_eq_of_lt (SeenSize.u64At_lt ..)] <;> rfl
  rw [br] at step11
  by_cases stop : height m a i ≤ scaled m a
  case pos =>
    rw [ite_eq_left stop] at step11
    simp only [ite_eq_left stop] at correct ⊢
    have H19 : Ready e a 19 (s11.setPC (s11.pc+32)) := H11.jump 32 (by decide)
    obtain ⟨f,walk,post⟩ := finish he ha _ H19 i live
      (by simp (config := {decide := true}) only [s11, s10, s9, getPc, getPS, getNext, getPutSame, getPutOther, idx, status] <;> rfl)
      (by simp (config := {decide := true}) only [s11, s10, s9, getPc, getPS, getNext, getPutSame, getPutOther, idx, status] <;> rfl) (by rw [success ok,correct])
    exact ⟨f,step8 _ _ (step9 _ _ (step10 _ _ (step11 _ _ (walk)))),post⟩

  rw [ite_eq_right stop] at step11
  simp only [ite_eq_right stop] at correct ⊢
  obtain ⟨f,walk,post⟩ := descend he ha fuel i live (go stop)
    (fun h => by rw [success ok,correct,ite_eq_left h]) _ H11.follow
      (by simp (config := {decide := true}) only [s11, s10, s9, getPc, getPS, getNext, getPutSame, getPutOther, base, slot, strideReg, status] <;> rfl)
      (by simp (config := {decide := true}) only [s11, s10, s9, getPc, getPS, getNext, getPutSame, getPutOther, base, slot, strideReg, status] <;> rfl)
      (by simp (config := {decide := true}) only [s11, s10, s9, getPc, getPS, getNext, getPutSame, getPutOther, base, slot, strideReg, status] <;> rfl)
      (by simp (config := {decide := true}) only [s11, s10, s9, getPc, getPS, getNext, getPutSame, getPutOther, base, slot, strideReg, status] <;> rfl)
      (by simp (config := {decide := true}) only [s11,s10,s9,getPc,getPS,getNext,getPutSame,getPutOther,status])
  exact ⟨f,step8 _ _ (step9 _ _ (step10 _ _ (step11 _ _ (walk)))),post⟩

private theorem loop {e : Env} {m : Lantern.Reference.Memory} {a : Args}
    (ok : high m a = 0) (he : Entry m a) (ha : admitted e m a) (fuel i : Nat) (live : i < a.size) (enough : i < fuel)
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

  let s1 := (put s0 9 (addr (target m a))).advancePC
  obtain ⟨step0,H1⟩ := readStep ha (s := s0) H0 9 2 0 a.slot (by decide) (by decide) rfl
    ((BitVec.add_zero _).trans slot)
    (fun _ hj => Or.inr (Or.inr (addr_within_sub he.slotFit (by decide : 0+8 ≤ 40) hj)))
  let s2 := (put s1 10 (addr (scaled m a))).advancePC
  obtain ⟨step1,H2⟩ := logicalStep ha (s := s1) H1 10 (addr (scaled m a))
    (by decide) (by decide) (scale a.shape) rfl (by
      rw [scaleStep,amountEq]
      have eq : get s1 9 = addr (target m a) := by rw [getNext,getPutSame _ _ _ (by decide)]
      rw [eq,CheckpointBlock.scaled]
      apply congrArg (fun v => (put s1 10 v).advancePC)
      apply BitVec.eq_of_toNat_eq
      simp only [BitVec.toNat_shiftLeft,BitVec.toNat_ofNat,target,Nat.mod_eq_of_lt (SeenSize.u64At_lt m a.slot)])
    (Event.mk.injEq .. |>.mpr ⟨H1.pc,H1.sp,rfl,rfl⟩) rfl rfl
  let s3 := (put s2 9 (addr (high m a))).advancePC
  have hi : high m a < 2^64 := Nat.lt_of_le_of_lt (Nat.shiftRight_le ..) (SeenSize.u64At_lt m a.slot)
  obtain ⟨step2,H3⟩ := logicalStep ha (s := s2) H2 9 (addr (high m a))
    (by decide) (by decide) (limit a.shape) rfl (by
      rw [limitStep,amountEq]
      have eq : get s2 9 = addr (target m a) := by
        simp (config := {decide := true}) only [s2,s1,getNext,getPutOther,getPutSame]
      have bits : addr (target m a) >>> ComputeStartSlotAtEpoch.shiftLimit a.preset = addr (high m a) := by
        rw [← BitVec.toNat_inj,BitVec.toNat_ushiftRight,BitVec.toNat_ofNat,BitVec.toNat_ofNat,
          Nat.mod_eq_of_lt hi, target, Nat.mod_eq_of_lt (SeenSize.u64At_lt m a.slot)]
        rfl
      rw [eq]; exact congrArg (fun v => (put s2 9 v).advancePC) bits)
    (Event.mk.injEq .. |>.mpr ⟨H2.pc,H2.sp,rfl,rfl⟩) rfl rfl
  have step3 : Fragment e s3 (e.prog.evalInst branch s3) (quiet e 3) :=
    one (s := s3) (i := ⟨3,by decide⟩) ha.1 (H3.mem.symm ▸ ha.2.loaded) H3.running H3.pc
      rfl rfl rfl (Event.mk.injEq .. |>.mpr ⟨H3.pc,H3.sp,rfl,rfl⟩)
  have eq : get s3 9 = 0 ↔ high m a = 0 := by
    simp (config := {decide := true}) only [s3,getNext,getPutSame]
    rw [← BitVec.toNat_inj,BitVec.toNat_ofNat,Nat.mod_eq_of_lt hi]; rfl
  rw [branchStep] at step3
  unfold footprint
  by_cases ok : high m a = 0
  case neg =>
    rw [ite_eq_left (mt eq.mp ok)] at step3
    rw [ite_eq_left ok]
    obtain ⟨f,done,post⟩ := err4 he ha _ (H3.jump 56 (by decide)) (overflow ok)
    exact ⟨f,step0 _ _ (step1 _ _ (step2 _ _ (step3 _ _ done))),post⟩
  rw [ite_eq_right (fun h => h (eq.mpr ok))] at step3
  rw [ite_eq_right (fun h => h ok)]
  let s4 := s3.advancePC
  have H4 : Ready e a 4 s4 := H3.follow
  let s5 := (put s4 4 (addr (u64At m (a.store+264)))).advancePC
  obtain ⟨step4,H5⟩ := readStep ha (s := s4) H4 4 0 264 (a.store+264)
    (by decide) (by decide) rfl (by rw [H4.right,← BitVec.ofNat_add])
    (fun _ hj => Or.inl (addr_within_sub he.storeFit (by omega : 264+8 ≤ a.extent) hj))
  let s6 := (put s5 4 (addr (a.store+start))).advancePC
  obtain ⟨step5,H6⟩ := logicalStep ha (s := s5) H5 4 (addr (a.store+start))
    (by decide) (by decide) (regOp .ADD (r 4) (r 0) (r 4)) rfl (by
      rw [addRegStep,H5.right]
      simp (config := {decide := true}) only [s5,getNext,getPutSame,he.blocks,BitVec.ofNat_add])
    (Event.mk.injEq .. |>.mpr ⟨H5.pc,H5.sp,rfl,rfl⟩) rfl rfl
  let s7 := (put s6 1 (addr (u64At m a.node))).advancePC
  obtain ⟨step6,H7⟩ := readStep ha (s := s6) H6 1 1 0 a.node
    (by decide) (by decide) rfl (by
      simp (config := {decide := true}) only [s6,s5,s4,s3,s2,s1,getNext,getPutOther,node,BitVec.add_zero])
    (fun _ hj => Or.inr (Or.inl (addr_within_sub he.nodeFit (by decide : 0+8 ≤ 8) hj)))
  let s8 := (put s7 8 (addr a.shape.bytes)).advancePC
  obtain ⟨step7,H8⟩ := logicalStep ha (s := s7) H7 8 (addr a.shape.bytes)
    (by decide) (by decide) (movZ 8 (BitVec.ofNat 16 a.shape.bytes)) rfl (by
      rw [movZStep]; cases a.shape <;> rfl)
    (Event.mk.injEq .. |>.mpr ⟨H7.pc,H7.sp,rfl,rfl⟩) rfl rfl
  obtain ⟨f,done,post⟩ := loop ok he ha a.size _ he.current he.current rfl _ H8
      (by simp (config := {decide := true}) only [s8,s7,s6,s5,s4,s3,s2,s1,getNext,getPutOther,getPutSame,slot,index] <;> rfl)
      (by simp (config := {decide := true}) only [s8,s7,s6,s5,s4,s3,s2,s1,getNext,getPutOther,getPutSame,slot,index] <;> rfl)
      (by simp (config := {decide := true}) only [s8,s7,s6,s5,s4,s3,s2,s1,getNext,getPutOther,getPutSame,slot,index] <;> rfl)
      (by simp (config := {decide := true}) only [s8,s7,s6,s5,s4,s3,s2,s1,getNext,getPutOther,getPutSame,slot,index] <;> rfl)
      (by simp (config := {decide := true}) only [s8,s7,s6,s5,s4,s3,s2,s1,getNext,getPutOther,getPutSame,slot,index] <;> rfl)
  exact ⟨f,step0 _ _ (step1 _ _ (step2 _ _ (step3 _ _ (step4 _ _ (step5 _ _ (step6 _ _ (step7 _ _ (done)))))))),post⟩

structure Safe (e : Env) (a : Args) (l : List Event) (fuel : Nat) : Prop where
  sp : ∀ ev ∈ l, ev.low = e.state.sp
  silent : calls e l = []
  accesses : ∀ x ∈ l.flatMap Event.accesses,
    (∃ d, d+8 ≤ 8 ∧ x = ⟨true,addr (a.out+d),8⟩) ∨
      (∃ d, d+8 ≤ a.extent ∧ x = ⟨false,addr (a.store+d),8⟩) ∨
      (∃ d, d+8 ≤ 8 ∧ x = ⟨false,addr (a.node+d),8⟩) ∨
      (∃ d, d+8 ≤ 40 ∧ x = ⟨false,addr (a.slot+d),8⟩)
  steps : l.length ≤ fuel

private theorem Safe.add {e : Env} {a : Args} {l : List Event} {fuel : Nat}
    (h : Safe e a l fuel) (i : Nat) (xs : List DataAccess)
    (ok : ∀ x ∈ xs, (∃ d, d+8 ≤ 8 ∧ x = ⟨true,addr (a.out+d),8⟩) ∨
      (∃ d, d+8 ≤ a.extent ∧ x = ⟨false,addr (a.store+d),8⟩) ∨
      (∃ d, d+8 ≤ 8 ∧ x = ⟨false,addr (a.node+d),8⟩) ∨
      (∃ d, d+8 ≤ 40 ∧ x = ⟨false,addr (a.slot+d),8⟩)) :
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
  h.add i _ (fun _ hx => Or.inr (Or.inr (Or.inr ⟨d,ok,List.mem_singleton.mp hx⟩)))

private theorem Safe.raise {e : Env} {a : Args} {l : List Event} {u v : Nat}
    (h : Safe e a l u) (le : u ≤ v) : Safe e a l v :=
  ⟨h.sp,h.silent,h.accesses,Nat.le_trans h.steps le⟩


private theorem safe (e : Env) (m : Lantern.Reference.Memory) (a : Args) (he : Entry m a)
    (fuel i : Nat) (live : i < a.size) :
    Safe e a (walkLog e m a fuel i) (8*fuel+20) := by
  have nil : Safe e a [] 0 := ⟨by simp,rfl,by simp,by simp⟩
  induction fuel generalizing i with
  | zero => rw [walkLog]; exact nil.raise (by omega)
  | succ fuel ih =>
    have fit := bounds he live
    have tail : Safe e a (if parent m a i = missing then missLog e
        else walkLog e m a fuel (parent m a i)) (8*fuel+20) := by
      split
      · exact ((nil.skip 16).skip 15).raise (by omega)
      next h => exact ih _ (Nat.lt_trans ((he.order i live).resolve_left h) live)
    rw [walkLog]
    split
    · have hit : Safe e a (finishLog e a i) 20 := by
        simp only [finishLog,row,Nat.add_assoc]
        have endLog := ((((nil.skip 38).skip 37).out 36 0 (by decide)).skip 35).skip 34
        have t3 := (((endLog.skip 33).skip 32).slot 31 32 (by decide)).store 30 (offset a i+24) (by omega)
        have t2 := (((t3.skip 29).skip 28).slot 27 24 (by decide)).store 26 (offset a i+16) (by omega)
        have t1 := (((t2.skip 25).skip 24).slot 23 16 (by decide)).store 22 (offset a i+8) (by omega)
        exact ((t1.skip 21).slot 20 8 (by decide)).store 19 (offset a i) (by omega)
      rw [show row a i + 64 = a.store + (offset a i + 64) from Nat.add_assoc ..]
      exact ((((hit.skip 11).skip 10).store 9 (offset a i+64) (by omega)).skip 8).raise (by omega)
    unfold walkLogRest
    simp only [row,Nat.add_assoc]
    exact (((((((tail.skip 14).skip 13).store 12 (offset a i+80) (by omega)).skip 11).skip 10).store 9 (offset a i+64) (by omega)).skip 8).raise (by omega)

theorem safety (e : Env) (m : Lantern.Reference.Memory) (a : Args) (he : Entry m a) :
    Safe e a (footprint e m a) (stepBound m a) := by
  have fit := bounds he he.current
  unfold offset start at fit
  have tail := safe e m a he a.size _ he.current
  unfold stepBound footprint
  split
  · have nil : Safe e a [] 0 := ⟨by simp,rfl,by simp,by simp⟩
    exact ((((((nil.skip 18).skip 17).skip 3).skip 2).skip 1).slot 0 0 (by decide)).raise (by omega)
  · have w := (((tail.skip 7).node 6 0 (by decide)).skip 5).store 4 264 (by omega)
    exact ((((w.skip 3).skip 2).skip 1).slot 0 0 (by decide)).raise (by omega)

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
      · simp only [walkLog,walkLogRest,← par,hgt,CheckpointBlock.scaled,tgt,ite_eq_left lost,missLog,finishLog,readLog,writeLog,quiet,pcAt,hb,hs]
      have step := ih _ (Nat.lt_trans ((he.order i live).resolve_left lost) live)
      simp only [walkLog,walkLogRest,← par,hgt,CheckpointBlock.scaled,tgt,ite_eq_right lost,step,missLog,finishLog,readLog,writeLog,quiet,pcAt,hb,hs]
  have first := aux a.size _ he.current
  simp only [footprint,CheckpointBlock.high,tgt,← idx,first,missLog,finishLog,readLog,writeLog,quiet,pcAt,hb,hs]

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

abbrev ControlTrace := Lantern.Reference.CheckpointIs.ControlTrace machine controlExecution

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
  cells := fun p => if sampleBase.toNat ≤ p.toNat ∧ p.toNat < sampleBase.toNat + 156 then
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
      change 0x37b040 ≤ q.toNat ∧ q.toNat < 0x37b040 + 156 at h
      omega
    · intro q hq
      change 0x3000000 - 0 ≤ q.toNat ∧ q.toNat < 0x3000000 at hq
      omega
    · intro q hq
      change (0x2000038 ≤ q.toNat ∧ q.toNat < 0x2000038 + 2552) ∨
        (0x2010000 ≤ q.toNat ∧ q.toNat < 0x2010000 + 8) ∨
        (0x2020000 ≤ q.toNat ∧ q.toNat < 0x2020000 + 40) at hq
      exact ((samplePerm) q (by omega)).1
    · intro q hq
      change 0x2100000 ≤ q.toNat ∧ q.toNat < 0x2100000 + 8 at hq
      exact (samplePerm) q (by omega)


end Lantern.Proofs.ARM64.lantern_checkpoint_is

namespace Lantern.ARM64.lantern_checkpoint_is

abbrev machine := Lantern.Proofs.ARM64.lantern_checkpoint_is.machine
abbrev stepBound := Lantern.Proofs.ARM64.lantern_checkpoint_is.stepBound

theorem equal : Lantern.Reference.CheckpointIs.spec.Equal .arm64 stepBound machine :=
  Lantern.Proofs.ARM64.lantern_checkpoint_is.equal

theorem publicTrace : Lantern.Reference.CheckpointIs.spec.PublicTrace machine :=
  Lantern.Proofs.ARM64.lantern_checkpoint_is.publicTrace

theorem nonVacuity : ∃ e m a, Lantern.Reference.CheckpointIs.spec.entry m a ∧ machine.admissible e m a :=
  Lantern.Proofs.ARM64.lantern_checkpoint_is.nonVacuity

theorem controlTrace : Lantern.Proofs.ARM64.lantern_checkpoint_is.ControlTrace :=
  Lantern.Proofs.ARM64.lantern_checkpoint_is.controlTrace

end Lantern.ARM64.lantern_checkpoint_is
