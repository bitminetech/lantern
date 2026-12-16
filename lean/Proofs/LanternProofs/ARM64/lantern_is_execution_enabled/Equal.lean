import LanternProofs.ARM64.lantern_seen_size.TailOps
import LanternProofs.ARM64.lantern_store_size.Execution
import LanternReference.GetMaxPayloadGasLimit
import LanternProofs.ExecutionEnabled
import LanternModels.ARM64.lantern_is_execution_enabledImage
import LanternProofs.ARM64.lantern_app_store_slot.Loop

namespace Lantern.Proofs.ARM64.lantern_is_execution_enabled

open Arm64 Lantern.Contract Lantern.Models Lantern.Models.ARM64
open Lantern.Reference Lantern.Reference.ExecutionEnabled
open Lantern.Proofs.ARM64.Contract Lantern.Proofs.ARM64.Helpers Lantern.Proofs.ARM64.Helpers.Mem
open Lantern.Proofs.ARM64.lantern_app_store_slot
  (r get put load movZ regOp retInst event loadStep movZStep immOp subResult cmpStep subC subZ addRegStep subRegStep retStep
    getPutSame getPutOther getNext getPc pcAt advancePcAt pcForward)

set_option linter.unusedSimpArgs false
set_option maxHeartbeats 2400000
set_option maxRecDepth 6144

private abbrev contract := spec


abbrev stepBound (_m : Lantern.Reference.Memory) (_a : Args) := 600

def words (p : Preset) := match p with
  | .mainnet => lantern_is_execution_enabled.words0
  | .minimal => lantern_is_execution_enabled.words1

private abbrev field (dst base : Nat) (off : BitVec 64) : Instr :=
  .ldr .W64 .X64 false (r dst) (.Offset (r base) off)

private abbrev publish (src : Nat) (off : BitVec 64) : Instr := .str .X64 (r src) (.Offset (r 2) off)

private abbrev mergeWord : Instr := .logicalShift .W64 .ORR (r 6) (r 6) (r 7) .LSL 0
private abbrev sh : Instr := .bitfield .W64 .UBFM (r 7) (r 7) 32 31
private abbrev high (p : Preset) : Instr :=
  .moveWide .W64 .MOVK (r 5) (BitVec.ofNat 16 (headerPart p / 65536)) 16
def instrs (p : Preset) : Array Instr :=
  #[movZ 5 (BitVec.ofNat 16 (headerPart p)),high p,regOp .ADD (r 5) (r 0) (r 5),
    field 5 5 0,regOp .ADD (r 5) (r 0) (r 5),movZ 4 0,
    field 6 5 528,field 7 5 544,mergeWord,
    field 7 5 552,mergeWord,field 7 5 408,
    sh,mergeWord,field 7 5 416,
    mergeWord,field 7 5 424,mergeWord,
    field 7 5 432,mergeWord,field 7 5 440,
    mergeWord,field 7 5 456,mergeWord,
    field 7 5 464,mergeWord,field 7 5 472,
    mergeWord,field 7 5 480,mergeWord,
    field 7 5 488,mergeWord,field 7 5 496,
    mergeWord,field 7 5 504,mergeWord,
    field 7 5 512,mergeWord,field 7 5 520,
    mergeWord,field 7 5 536,mergeWord,
    movZ 8 50,field 7 5 8,mergeWord,
    immOp .ADD 5 5 8,immOp .SUB 8 8 1,.cbz .W64 true (r 8) (-16),
    .cbz .W64 true (r 6) 36,.cbz .W64 true (r 4) 24,field 5 1 (addr (payloadPart p)),
    regOp .ADD (r 5) (r 1) (r 5),movZ 4 1,movZ 6 0,
    .b (-172),movZ 4 0,.b 8,
    movZ 4 1,publish 4 0,movZ 0 0,
    retInst]

theorem decoded (p : Preset) (i : Fin 61) : decode (words p)[i.val]! = some (instrs p)[i.val]! := by
  cases p <;> decide +revert

def program (e : Env) (p : Preset) : Program := .ofWords e.base (words p).toList

structure Image (e : Env) (p : Preset) : Prop where
  offset : e.entryOffset = 0
  size : e.textBytes = 244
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
    (placed : e.prog.CodeLoaded s.mem) {i : Fin 61} (pc : s.pc = pcAt e i.val) :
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
  have hsize : e.prog.code.length = 244 := by
    rw [h.prog, program, ofWords_code_length]
    cases p <;> decide
  have hbase : e.prog.base = e.base := by rw [h.prog, program]; rfl
  have hout : ¬Within out 8 (e.prog.base + addr i) := fun hw => by
    apply apart _ hw
    rw [hbase, hsize] at hfit
    have hi' : i < 244 := hsize ▸ hi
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

private theorem one {e : Env} {s t : State} {ev : Event} {i : Fin 61}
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

private structure Ready (e : Env) (a : Args) (i : Nat) (s : State) : Prop where
  pc : s.pc = pcAt e i
  running : s.status = .Running
  mem : s.mem = e.state.mem
  sp : s.sp = e.state.sp
  fp : floatingState s = floatingState e.state
  right : get s 0 = addr a.state
  out : get s 2 = addr a.out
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
    (dst base off p : Nat) (small : dst < 18 ∧ dst ≠ 0 ∧ dst ≠ 2)
    (hi : i < 61) (op : (instrs a.preset)[i]! = field dst base (addr off))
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
    · simp only [b,getNext,getPutOther _ _ _ _ (show 2#5 ≠ BitVec.ofNat 5 dst by
        intro eq;have h := congrArg BitVec.toNat eq;simp only [BitVec.toNat_ofNat] at h;omega),h.out]
    · intro j lo up
      simp only [b,getNext,getPutOther _ _ _ _ (apartReg lo up (show dst < 18 by omega)),h.saved j lo up]

private theorem logicalStep {e : Env} {m : Lantern.Reference.Memory} {a : Args}
    (ha : admitted e m a) {s : State} {i : Nat} (h : Ready e a i s)
    (dst : Nat) (v : BitVec 64) (small : dst < 18 ∧ dst ≠ 0 ∧ dst ≠ 2)
    (hi : i < 61) (op : Instr) (hw : (instrs a.preset)[i]! = op)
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
    · simp only [b,getNext,getPutOther _ _ _ _ (show 2#5 ≠ BitVec.ofNat 5 dst by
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
    (hc : s.mem.canWrite (get s 2 + off) 8 = true) :
    p.evalInst (publish src off) s =
      (s.setMem (s.mem.write64 (get s 2 + off) (get s src))).advancePC := by
  change s.mem.canWrite (s.readReg64 (.gpr 2#5) + off) 8 = true at hc
  simp [Program.evalInst, publish, execInstWithSvc, execStr, checkAddrSPAligned, checkRegSPAligned,
    evalAddrMode, AddrMode.baseReg, MemWidth.bytes, Memory.writeSized, argReg, hc]
  rfl

private theorem emit {e : Env} {a : Args} {m : Lantern.Reference.Memory} (ha : admitted e m a)
    {b : State} (loaded : e.prog.CodeLoaded b.mem) (run : b.status = .Running) (sp : b.sp = e.state.sp)
    (k src off p n : Nat) (small : k < 61) (pc : b.pc = pcAt e k)
    (op : (instrs a.preset)[k]! = publish src (addr off)) (ptr : get b 2 + addr off = addr p)
    (value : get b src = addr n) (bound : n < 2^64) (hf : Fits p 8)
    (perm : ∀ q, Writable a q → b.mem.canWrite q 1 = true)
    (allow : ∀ q, Within p 8 q → Writable a q) :
    let c := (b.setMem (b.mem.write64 (addr p) (addr n))).advancePC
    Fragment e b c (writeLog e k p) ∧ e.prog.CodeLoaded c.mem ∧ Write b.mem.read8 p n c.mem.read8 := by
  intro c
  have store : e.prog.evalInst (publish src (addr off)) b = c := by
    have hc : b.mem.canWrite (get b 2 + addr off) 8 = true := by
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


private theorem mergeStep (p : Program) (s : State) :
    p.evalInst mergeWord s = (put s 6 (get s 6 ||| get s 7)).advancePC := by
  simp [Program.evalInst, execInstWithSvc, shiftVal, shift64, evalLogical, State.readReg, State.writeReg,
    mergeWord]

private theorem publishFlag {e : Env} {a : Args} {m : Lantern.Reference.Memory}
    (he : Entry m a) (ha : admitted e m a) (b : State) (h : Ready e a 58 b)
    (v : Nat) (hv : v ≤ 1) (val : get b 4 = addr v)
    (hit : ref m a = v) :
    Runs e m a b [writeLog e 58 a.out,quiet e 59,quiet e 60] := by
  have loaded : e.prog.CodeLoaded b.mem := h.mem.symm ▸ ha.2.loaded
  have perm (q) (w : Writable a q) : b.mem.canWrite q 1 = true := by
    rw [h.mem]; exact (ha.2.writePerm q w).2
  obtain ⟨st1,loaded2,w⟩ := emit ha loaded h.running h.sp 58 4 0 a.out v
    (by decide) h.pc rfl ((BitVec.add_zero _).trans h.out) val
    (by omega) he.outFits perm (fun _ w => w)
  let c := (b.setMem (b.mem.write64 (addr a.out) (addr v))).advancePC
  have pc : c.pc = pcAt e 59 := advancePcAt (s := b.setMem _) h.pc
  let d := (put c 0 0).advancePC
  let f := d.setPC (ret e)
  have pd : d.pc = pcAt e 60 := advancePcAt (s := put c 0 0) pc
  have saved (k : Nat) (lo : 18 ≤ k) (up : k ≤ 30) : get d k = get e.state k := by
    have same : get c k = get b k := rfl
    simp only [d,getNext,getPutOther _ _ _ _ (apartReg lo up (by decide : 0 < 18)),same]
    exact h.saved k lo up
  have last : e.prog.evalInst retInst d = f := by
    rw [retStep,saved 30 (by decide) (by decide)]
    rfl
  have fetched := fetch (s := d) (i := ⟨60,by decide⟩) ha.1 loaded2 pd
  change _ = some retInst at fetched
  have done := DWalk.last (s := d) (prog := e.prog) (mkEv := e.mkEvent) h.running
    fetched (by rfl) (by rw [last]; exact h.running)
  have obs : e.mkEvent retInst d = quiet e 60 := by
    rw [ha.1.mkEvent]
    exact Event.mk.injEq .. |>.mpr ⟨pd,h.sp,rfl,rfl⟩
  rw [last,obs] at done

  have third : Fragment e c d (quiet e 59) :=
    one (s := c) (i := ⟨59,by decide⟩) ha.1 loaded2 h.running pc rfl rfl
      (movZStep e.prog c 0 0) (Event.mk.injEq .. |>.mpr ⟨pc,h.sp,rfl,rfl⟩)
  refine ⟨f,st1 _ _ (third _ _ done),⟨⟨⟨rfl,h.sp,?_,?_⟩,h.fp⟩,h.running,?_,?_⟩,?_⟩
  · intro j lo up
    exact saved j (by omega) (by omega)
  · exact saved 18 (by decide) (by decide)
  · intro x
    change (b.mem.write64 (addr a.out) (addr v)).perm x = _
    rw [perm_write64,h.mem]
  · intro x hx
    change (b.mem.write64 (addr a.out) (addr v)).isLazyFree x = _
    rw [h.mem]
    exact isLazyFree_write64_false _ _ _ _ hx
  · simp only [f,d,getPc,getNext,getPutSame _ 0 _ (by decide)]
    have mem : b.mem.read8 = m := by rw [h.mem];exact funext ha.2.memory
    rw [mem] at w
    exact postHit he hit w



def loopLog (e : Env) (b : Nat) (tail : List Event) : Nat → List Event
  | 0 => tail
  | n+1 => readLog e 43 (b+8) ::
    quiet e 44 :: quiet e 45 :: quiet e 46 :: quiet e 47 ::
    loopLog e (b+8) tail n

def suffixLog (e : Env) (b : Nat) (tail : List Event) :=
  readLog e 11 (b+408) ::
    quiet e 12 :: quiet e 13 :: readLog e 14 (b+416) :: quiet e 15 ::
    readLog e 16 (b+424) :: quiet e 17 :: readLog e 18 (b+432) :: quiet e 19 ::
    readLog e 20 (b+440) :: quiet e 21 :: readLog e 22 (b+456) :: quiet e 23 ::
    readLog e 24 (b+464) :: quiet e 25 :: readLog e 26 (b+472) :: quiet e 27 ::
    readLog e 28 (b+480) :: quiet e 29 :: readLog e 30 (b+488) :: quiet e 31 ::
    readLog e 32 (b+496) :: quiet e 33 :: readLog e 34 (b+504) :: quiet e 35 ::
    readLog e 36 (b+512) :: quiet e 37 :: readLog e 38 (b+520) :: quiet e 39 ::
    readLog e 40 (b+536) :: quiet e 41 :: quiet e 42 :: loopLog e b tail 50

def doneLog (e : Env) (a : Args) := writeLog e 58 a.out :: quiet e 59 ::
    quiet e 60 :: []

def secondLog (e : Env) (m : Lantern.Reference.Memory) (a : Args) :=
  readLog e 50 (a.body+payloadPart a.preset) :: quiet e 51 ::
    quiet e 52 :: quiet e 53 :: quiet e 54 :: suffixLog e (payloadBase m a)
    (quiet e 48 :: if payloadFold m a = 0 then quiet e 49 :: quiet e 55 :: quiet e 56 :: doneLog e a else quiet e 57 :: doneLog e a)

def footprint (e : Env) (m : Lantern.Reference.Memory) (a : Args) :=
  quiet e 0 :: quiet e 1 :: quiet e 2 :: readLog e 3 (a.state + headerPart a.preset) ::
    quiet e 4 :: quiet e 5 :: readLog e 6 (hbase m a+528) :: readLog e 7 (hbase m a+544) ::
    quiet e 8 :: readLog e 9 (hbase m a+552) :: quiet e 10 :: suffixLog e (hbase m a)
    (quiet e 48 :: if headerFold m a = 0 then quiet e 49 :: secondLog e m a else quiet e 57 :: doneLog e a)

private theorem shiftStep (p : Program) (s : State) :
    p.evalInst sh s = (put s 7 (get s 7 <<< 32)).advancePC := by rfl

private theorem incStep (p : Program) (s : State) :
    p.evalInst (immOp .ADD 5 5 8) s = (put s 5 (get s 5 + 8)).advancePC := by
  change (put s 5 (AddWithCarry64 (get s 5) 8 false).1).advancePC = _
  rw [addWithCarry64_false_res]

private theorem decStep (p : Program) (s : State) :
    p.evalInst (immOp .SUB 8 8 1) s = (put s 8 (get s 8 - 1)).advancePC := by
  change (put s 8 (AddWithCarry64 (get s 8) (~~~1) true).1).advancePC = _
  rw [subResult]

private theorem iterate {e : Env} {m : Lantern.Reference.Memory} {a : Args}
    (he : Entry m a) (ha : admitted e m a) (mode : Lantern.Reference.Address)
    (tail : List Event) (n b : Nat) (v : Lantern.Reference.Address)
    (limit : n < 50) (hs : Inside a b (8 + 8*(n+1))) (s43 : State) (H43 : Ready e a 43 s43)
    (ptr : get s43 5 = addr b) (acc : get s43 6 = v) (md : get s43 4 = mode)
    (cnt : get s43 8 = addr (n+1)) (body : get s43 1 = addr a.body)
    (next : ∀ t, Ready e a 48 t → get t 4 = mode → get t 1 = addr a.body →
      get t 6 = scan m b v (n+1) → Runs e m a t tail) :
    Runs e m a s43 (loopLog e b tail (n+1)) := by
  induction n using Nat.strongRecOn generalizing b v s43 with
  | ind n ih =>
  rw [loopLog]
  rw [scan] at next
  obtain ⟨step43,H44⟩ := readStep ha (s := s43) H43 7 5 8 (b+8)
    (by decide) (by decide) rfl (by rw [ptr,← BitVec.ofNat_add])
    (fun _ hj => (hs.sub (by omega) (by omega) : Inside a (b+8) 8).read he hj)
  let s44 := (put s43 7 (addr (u64At m (b+8)))).advancePC
  let s45 := (put s44 6 (v ||| limb m b 8)).advancePC
  obtain ⟨step44,H45⟩ := logicalStep ha (s := s44) H44 6 (v ||| limb m b 8)
    (by decide) (by decide) (mergeWord) rfl (by
      rw [mergeStep]; simp (config := {decide := true}) only [s44, getNext, getPutSame, getPutOther, getPc, getPS, acc, limb] <;> rfl)
    (Event.mk.injEq .. |>.mpr ⟨H44.pc,H44.sp,rfl,rfl⟩) rfl rfl
  let s46 := (put s45 5 (addr (b+8))).advancePC
  obtain ⟨step45,H46⟩ := logicalStep ha (s := s45) H45 5 (addr (b+8))
    (by decide) (by decide) (immOp .ADD 5 5 8) rfl (by
      rw [incStep]; simp (config := {decide := true}) only [s45, s44, getNext, getPutSame, getPutOther, getPc, getPS, ptr, BitVec.ofNat_add] <;> rfl)
    (Event.mk.injEq .. |>.mpr ⟨H45.pc,H45.sp,rfl,rfl⟩) rfl rfl
  let s47 := (put s46 8 (addr n)).advancePC
  obtain ⟨step46,H47⟩ := logicalStep ha (s := s46) H46 8 (addr n)
    (by decide) (by decide) (immOp .SUB 8 8 1) rfl (by
      rw [decStep]; simp (config := {decide := true}) only [s46, s45, s44, getNext, getPutSame, getPutOther, getPc, getPS, cnt, predecessor] <;> rfl)
    (Event.mk.injEq .. |>.mpr ⟨H46.pc,H46.sp,rfl,rfl⟩) rfl rfl
  have count : get s47 8 = addr n := by simp (config := {decide := true}) only [s47, getNext, getPutSame, getPutOther, getPc, getPS] <;> rfl
  have step47 : Fragment e s47
      (if addr n ≠ 0 then s47.setPC (s47.pc+(-16)) else s47.advancePC) (quiet e 47) :=
    one (s := s47) (i := ⟨47,by decide⟩) ha.1 (H47.mem.symm ▸ ha.2.loaded) H47.running H47.pc
      rfl rfl (by
        change (if !(get s47 8 == 0) then s47.setPC (s47.pc+(-16)) else s47.advancePC) = _
        simp only [count, Bool.not_eq_true', beq_eq_false_iff_ne] <;> rfl)
      (Event.mk.injEq .. |>.mpr ⟨H47.pc,H47.sp,rfl,rfl⟩)
  have rest : Runs e m a (if addr n ≠ 0 then s47.setPC (s47.pc+(-16)) else s47.advancePC) (loopLog e (b+8) tail n) := by
    cases n with
    | zero =>
      rw [ite_eq_right (by decide),loopLog]
      apply next _ H47.follow
      · simp (config := {decide := true}) only [s47, s46, s45, s44, getNext, getPutSame, getPutOther, getPc, getPS, md] <;> rfl
      · simp (config := {decide := true}) only [s47, s46, s45, s44, getNext, getPutSame, getPutOther, getPc, getPS, body] <;> rfl
      · simp (config := {decide := true}) only [s47, s46, s45, s44, getNext, getPutSame, getPutOther, getPc, getPS, scan] <;> rfl
    | succ k =>
      rw [ite_eq_left ((nz (by omega)).mpr (by omega))]
      apply ih k (by omega) (b+8) (v ||| limb m b 8) (by omega)
        (hs.sub (by omega) (by omega)) _ (H47.jump (-16) (by decide))
      · simp (config := {decide := true}) only [s47, s46, s45, s44, getNext, getPutSame, getPutOther, getPc, getPS, ptr] <;> rfl
      · simp (config := {decide := true}) only [s47, s46, s45, s44, getNext, getPutSame, getPutOther, getPc, getPS, acc] <;> rfl
      · simp (config := {decide := true}) only [s47, s46, s45, s44, getNext, getPutSame, getPutOther, getPc, getPS, md] <;> rfl
      · simp (config := {decide := true}) only [s47, s46, s45, s44, getNext, getPutSame, getPutOther, getPc, getPS, count] <;> rfl
      · simp (config := {decide := true}) only [s47, s46, s45, s44, getNext, getPutSame, getPutOther, getPc, getPS, body] <;> rfl
      · exact next
  obtain ⟨f,walk,post⟩ := rest
  exact ⟨f,step43 _ _ (step44 _ _ (step45 _ _ (step46 _ _ (step47 _ _ (walk))))),post⟩

private theorem sweep {e : Env} {m : Lantern.Reference.Memory} {a : Args}
    (he : Entry m a) (ha : admitted e m a) (mode : Lantern.Reference.Address)
    (tail : List Event) (b : Nat) (v : Lantern.Reference.Address)
    (hs : Inside a b 544) (s11 : State) (H11 : Ready e a 11 s11)
    (ptr : get s11 5 = addr b) (acc : get s11 6 = v) (md : get s11 4 = mode)
    (body : get s11 1 = addr a.body)
    (next : ∀ t, Ready e a 48 t → get t 4 = mode → get t 1 = addr a.body →
      get t 6 = scan m b (suffix m b v) 50 → Runs e m a t tail) :
    Runs e m a s11 (suffixLog e b tail) := by
  unfold suffixLog
  obtain ⟨step11,H12⟩ := readStep ha (s := s11) H11 7 5 408 (b+408)
    (by decide) (by decide) rfl (by simp (config := {decide := true}) only [getNext, getPutSame, getPutOther, getPc, getPS, ptr, ← BitVec.ofNat_add] <;> rfl)
    (fun _ hj => (hs.sub (by omega) (by omega) : Inside a (b+408) 8).read he hj)
  let s12 := (put s11 7 (addr (u64At m (b+408)))).advancePC
  let s13 := (put s12 7 (limb m b 408 <<< 32)).advancePC
  obtain ⟨step12,H13⟩ := logicalStep ha (s := s12) H12 7 (limb m b 408 <<< 32)
    (by decide) (by decide) (sh) rfl (by
      rw [shiftStep]; simp (config := {decide := true}) only [s12, getNext, getPutSame, getPutOther, getPc, getPS, limb] <;> rfl)
    (Event.mk.injEq .. |>.mpr ⟨H12.pc,H12.sp,rfl,rfl⟩) rfl rfl
  let s14 := (put s13 6 (v ||| (limb m b 408 <<< 32))).advancePC
  obtain ⟨step13,H14⟩ := logicalStep ha (s := s13) H13 6 (v ||| (limb m b 408 <<< 32))
    (by decide) (by decide) (mergeWord) rfl (by
      rw [mergeStep]; simp (config := {decide := true}) only [s13, s12, getNext, getPutSame, getPutOther, getPc, getPS, acc] <;> rfl)
    (Event.mk.injEq .. |>.mpr ⟨H13.pc,H13.sp,rfl,rfl⟩) rfl rfl
  obtain ⟨step14,H15⟩ := readStep ha (s := s14) H14 7 5 416 (b+416)
    (by decide) (by decide) rfl (by simp (config := {decide := true}) only [s14, s13, s12, getNext, getPutSame, getPutOther, getPc, getPS, ptr, ← BitVec.ofNat_add] <;> rfl)
    (fun _ hj => (hs.sub (by omega) (by omega) : Inside a (b+416) 8).read he hj)
  let s15 := (put s14 7 (addr (u64At m (b+416)))).advancePC
  let s16 := (put s15 6 (v ||| (limb m b 408 <<< 32) ||| limb m b 416)).advancePC
  obtain ⟨step15,H16⟩ := logicalStep ha (s := s15) H15 6 (v ||| (limb m b 408 <<< 32) ||| limb m b 416)
    (by decide) (by decide) (mergeWord) rfl (by
      rw [mergeStep]; simp (config := {decide := true}) only [s15, s14, getNext, getPutSame, getPutOther, getPc, getPS, limb] <;> rfl)
    (Event.mk.injEq .. |>.mpr ⟨H15.pc,H15.sp,rfl,rfl⟩) rfl rfl
  obtain ⟨step16,H17⟩ := readStep ha (s := s16) H16 7 5 424 (b+424)
    (by decide) (by decide) rfl (by simp (config := {decide := true}) only [s16, s15, s14, s13, s12, getNext, getPutSame, getPutOther, getPc, getPS, ptr, ← BitVec.ofNat_add] <;> rfl)
    (fun _ hj => (hs.sub (by omega) (by omega) : Inside a (b+424) 8).read he hj)
  let s17 := (put s16 7 (addr (u64At m (b+424)))).advancePC
  let s18 := (put s17 6 (v ||| (limb m b 408 <<< 32) ||| limb m b 416 ||| limb m b 424)).advancePC
  obtain ⟨step17,H18⟩ := logicalStep ha (s := s17) H17 6 (v ||| (limb m b 408 <<< 32) ||| limb m b 416 ||| limb m b 424)
    (by decide) (by decide) (mergeWord) rfl (by
      rw [mergeStep]; simp (config := {decide := true}) only [s17, s16, getNext, getPutSame, getPutOther, getPc, getPS, limb] <;> rfl)
    (Event.mk.injEq .. |>.mpr ⟨H17.pc,H17.sp,rfl,rfl⟩) rfl rfl
  obtain ⟨step18,H19⟩ := readStep ha (s := s18) H18 7 5 432 (b+432)
    (by decide) (by decide) rfl (by simp (config := {decide := true}) only [s18, s17, s16, s15, s14, s13, s12, getNext, getPutSame, getPutOther, getPc, getPS, ptr, ← BitVec.ofNat_add] <;> rfl)
    (fun _ hj => (hs.sub (by omega) (by omega) : Inside a (b+432) 8).read he hj)
  let s19 := (put s18 7 (addr (u64At m (b+432)))).advancePC
  let s20 := (put s19 6 (v ||| (limb m b 408 <<< 32) ||| limb m b 416 ||| limb m b 424 ||| limb m b 432)).advancePC
  obtain ⟨step19,H20⟩ := logicalStep ha (s := s19) H19 6 (v ||| (limb m b 408 <<< 32) ||| limb m b 416 ||| limb m b 424 ||| limb m b 432)
    (by decide) (by decide) (mergeWord) rfl (by
      rw [mergeStep]; simp (config := {decide := true}) only [s19, s18, getNext, getPutSame, getPutOther, getPc, getPS, limb] <;> rfl)
    (Event.mk.injEq .. |>.mpr ⟨H19.pc,H19.sp,rfl,rfl⟩) rfl rfl
  obtain ⟨step20,H21⟩ := readStep ha (s := s20) H20 7 5 440 (b+440)
    (by decide) (by decide) rfl (by simp (config := {decide := true}) only [s20, s19, s18, s17, s16, s15, s14, s13, s12, getNext, getPutSame, getPutOther, getPc, getPS, ptr, ← BitVec.ofNat_add] <;> rfl)
    (fun _ hj => (hs.sub (by omega) (by omega) : Inside a (b+440) 8).read he hj)
  let s21 := (put s20 7 (addr (u64At m (b+440)))).advancePC
  let s22 := (put s21 6 (v ||| (limb m b 408 <<< 32) ||| limb m b 416 ||| limb m b 424 ||| limb m b 432 ||| limb m b 440)).advancePC
  obtain ⟨step21,H22⟩ := logicalStep ha (s := s21) H21 6 (v ||| (limb m b 408 <<< 32) ||| limb m b 416 ||| limb m b 424 ||| limb m b 432 ||| limb m b 440)
    (by decide) (by decide) (mergeWord) rfl (by
      rw [mergeStep]; simp (config := {decide := true}) only [s21, s20, getNext, getPutSame, getPutOther, getPc, getPS, limb] <;> rfl)
    (Event.mk.injEq .. |>.mpr ⟨H21.pc,H21.sp,rfl,rfl⟩) rfl rfl
  obtain ⟨step22,H23⟩ := readStep ha (s := s22) H22 7 5 456 (b+456)
    (by decide) (by decide) rfl (by simp (config := {decide := true}) only [s22, s21, s20, s19, s18, s17, s16, s15, s14, s13, s12, getNext, getPutSame, getPutOther, getPc, getPS, ptr, ← BitVec.ofNat_add] <;> rfl)
    (fun _ hj => (hs.sub (by omega) (by omega) : Inside a (b+456) 8).read he hj)
  let s23 := (put s22 7 (addr (u64At m (b+456)))).advancePC
  let s24 := (put s23 6 (v ||| (limb m b 408 <<< 32) ||| limb m b 416 ||| limb m b 424 ||| limb m b 432 ||| limb m b 440 ||| limb m b 456)).advancePC
  obtain ⟨step23,H24⟩ := logicalStep ha (s := s23) H23 6 (v ||| (limb m b 408 <<< 32) ||| limb m b 416 ||| limb m b 424 ||| limb m b 432 ||| limb m b 440 ||| limb m b 456)
    (by decide) (by decide) (mergeWord) rfl (by
      rw [mergeStep]; simp (config := {decide := true}) only [s23, s22, getNext, getPutSame, getPutOther, getPc, getPS, limb] <;> rfl)
    (Event.mk.injEq .. |>.mpr ⟨H23.pc,H23.sp,rfl,rfl⟩) rfl rfl
  obtain ⟨step24,H25⟩ := readStep ha (s := s24) H24 7 5 464 (b+464)
    (by decide) (by decide) rfl (by simp (config := {decide := true}) only [s24, s23, s22, s21, s20, s19, s18, s17, s16, s15, s14, s13, s12, getNext, getPutSame, getPutOther, getPc, getPS, ptr, ← BitVec.ofNat_add] <;> rfl)
    (fun _ hj => (hs.sub (by omega) (by omega) : Inside a (b+464) 8).read he hj)
  let s25 := (put s24 7 (addr (u64At m (b+464)))).advancePC
  let s26 := (put s25 6 (v ||| (limb m b 408 <<< 32) ||| limb m b 416 ||| limb m b 424 ||| limb m b 432 ||| limb m b 440 ||| limb m b 456 ||| limb m b 464)).advancePC
  obtain ⟨step25,H26⟩ := logicalStep ha (s := s25) H25 6 (v ||| (limb m b 408 <<< 32) ||| limb m b 416 ||| limb m b 424 ||| limb m b 432 ||| limb m b 440 ||| limb m b 456 ||| limb m b 464)
    (by decide) (by decide) (mergeWord) rfl (by
      rw [mergeStep]; simp (config := {decide := true}) only [s25, s24, getNext, getPutSame, getPutOther, getPc, getPS, limb] <;> rfl)
    (Event.mk.injEq .. |>.mpr ⟨H25.pc,H25.sp,rfl,rfl⟩) rfl rfl
  obtain ⟨step26,H27⟩ := readStep ha (s := s26) H26 7 5 472 (b+472)
    (by decide) (by decide) rfl (by simp (config := {decide := true}) only [s26, s25, s24, s23, s22, s21, s20, s19, s18, s17, s16, s15, s14, s13, s12, getNext, getPutSame, getPutOther, getPc, getPS, ptr, ← BitVec.ofNat_add] <;> rfl)
    (fun _ hj => (hs.sub (by omega) (by omega) : Inside a (b+472) 8).read he hj)
  let s27 := (put s26 7 (addr (u64At m (b+472)))).advancePC
  let s28 := (put s27 6 (v ||| (limb m b 408 <<< 32) ||| limb m b 416 ||| limb m b 424 ||| limb m b 432 ||| limb m b 440 ||| limb m b 456 ||| limb m b 464 ||| limb m b 472)).advancePC
  obtain ⟨step27,H28⟩ := logicalStep ha (s := s27) H27 6 (v ||| (limb m b 408 <<< 32) ||| limb m b 416 ||| limb m b 424 ||| limb m b 432 ||| limb m b 440 ||| limb m b 456 ||| limb m b 464 ||| limb m b 472)
    (by decide) (by decide) (mergeWord) rfl (by
      rw [mergeStep]; simp (config := {decide := true}) only [s27, s26, getNext, getPutSame, getPutOther, getPc, getPS, limb] <;> rfl)
    (Event.mk.injEq .. |>.mpr ⟨H27.pc,H27.sp,rfl,rfl⟩) rfl rfl
  obtain ⟨step28,H29⟩ := readStep ha (s := s28) H28 7 5 480 (b+480)
    (by decide) (by decide) rfl (by simp (config := {decide := true}) only [s28, s27, s26, s25, s24, s23, s22, s21, s20, s19, s18, s17, s16, s15, s14, s13, s12, getNext, getPutSame, getPutOther, getPc, getPS, ptr, ← BitVec.ofNat_add] <;> rfl)
    (fun _ hj => (hs.sub (by omega) (by omega) : Inside a (b+480) 8).read he hj)
  let s29 := (put s28 7 (addr (u64At m (b+480)))).advancePC
  let s30 := (put s29 6 (v ||| (limb m b 408 <<< 32) ||| limb m b 416 ||| limb m b 424 ||| limb m b 432 ||| limb m b 440 ||| limb m b 456 ||| limb m b 464 ||| limb m b 472 ||| limb m b 480)).advancePC
  obtain ⟨step29,H30⟩ := logicalStep ha (s := s29) H29 6 (v ||| (limb m b 408 <<< 32) ||| limb m b 416 ||| limb m b 424 ||| limb m b 432 ||| limb m b 440 ||| limb m b 456 ||| limb m b 464 ||| limb m b 472 ||| limb m b 480)
    (by decide) (by decide) (mergeWord) rfl (by
      rw [mergeStep]; simp (config := {decide := true}) only [s29, s28, getNext, getPutSame, getPutOther, getPc, getPS, limb] <;> rfl)
    (Event.mk.injEq .. |>.mpr ⟨H29.pc,H29.sp,rfl,rfl⟩) rfl rfl
  obtain ⟨step30,H31⟩ := readStep ha (s := s30) H30 7 5 488 (b+488)
    (by decide) (by decide) rfl (by simp (config := {decide := true}) only [s30, s29, s28, s27, s26, s25, s24, s23, s22, s21, s20, s19, s18, s17, s16, s15, s14, s13, s12, getNext, getPutSame, getPutOther, getPc, getPS, ptr, ← BitVec.ofNat_add] <;> rfl)
    (fun _ hj => (hs.sub (by omega) (by omega) : Inside a (b+488) 8).read he hj)
  let s31 := (put s30 7 (addr (u64At m (b+488)))).advancePC
  let s32 := (put s31 6 (v ||| (limb m b 408 <<< 32) ||| limb m b 416 ||| limb m b 424 ||| limb m b 432 ||| limb m b 440 ||| limb m b 456 ||| limb m b 464 ||| limb m b 472 ||| limb m b 480 ||| limb m b 488)).advancePC
  obtain ⟨step31,H32⟩ := logicalStep ha (s := s31) H31 6 (v ||| (limb m b 408 <<< 32) ||| limb m b 416 ||| limb m b 424 ||| limb m b 432 ||| limb m b 440 ||| limb m b 456 ||| limb m b 464 ||| limb m b 472 ||| limb m b 480 ||| limb m b 488)
    (by decide) (by decide) (mergeWord) rfl (by
      rw [mergeStep]; simp (config := {decide := true}) only [s31, s30, getNext, getPutSame, getPutOther, getPc, getPS, limb] <;> rfl)
    (Event.mk.injEq .. |>.mpr ⟨H31.pc,H31.sp,rfl,rfl⟩) rfl rfl
  obtain ⟨step32,H33⟩ := readStep ha (s := s32) H32 7 5 496 (b+496)
    (by decide) (by decide) rfl (by simp (config := {decide := true}) only [s32, s31, s30, s29, s28, s27, s26, s25, s24, s23, s22, s21, s20, s19, s18, s17, s16, s15, s14, s13, s12, getNext, getPutSame, getPutOther, getPc, getPS, ptr, ← BitVec.ofNat_add] <;> rfl)
    (fun _ hj => (hs.sub (by omega) (by omega) : Inside a (b+496) 8).read he hj)
  let s33 := (put s32 7 (addr (u64At m (b+496)))).advancePC
  let s34 := (put s33 6 (v ||| (limb m b 408 <<< 32) ||| limb m b 416 ||| limb m b 424 ||| limb m b 432 ||| limb m b 440 ||| limb m b 456 ||| limb m b 464 ||| limb m b 472 ||| limb m b 480 ||| limb m b 488 ||| limb m b 496)).advancePC
  obtain ⟨step33,H34⟩ := logicalStep ha (s := s33) H33 6 (v ||| (limb m b 408 <<< 32) ||| limb m b 416 ||| limb m b 424 ||| limb m b 432 ||| limb m b 440 ||| limb m b 456 ||| limb m b 464 ||| limb m b 472 ||| limb m b 480 ||| limb m b 488 ||| limb m b 496)
    (by decide) (by decide) (mergeWord) rfl (by
      rw [mergeStep]; simp (config := {decide := true}) only [s33, s32, getNext, getPutSame, getPutOther, getPc, getPS, limb] <;> rfl)
    (Event.mk.injEq .. |>.mpr ⟨H33.pc,H33.sp,rfl,rfl⟩) rfl rfl
  obtain ⟨step34,H35⟩ := readStep ha (s := s34) H34 7 5 504 (b+504)
    (by decide) (by decide) rfl (by simp (config := {decide := true}) only [s34, s33, s32, s31, s30, s29, s28, s27, s26, s25, s24, s23, s22, s21, s20, s19, s18, s17, s16, s15, s14, s13, s12, getNext, getPutSame, getPutOther, getPc, getPS, ptr, ← BitVec.ofNat_add] <;> rfl)
    (fun _ hj => (hs.sub (by omega) (by omega) : Inside a (b+504) 8).read he hj)
  let s35 := (put s34 7 (addr (u64At m (b+504)))).advancePC
  let s36 := (put s35 6 (v ||| (limb m b 408 <<< 32) ||| limb m b 416 ||| limb m b 424 ||| limb m b 432 ||| limb m b 440 ||| limb m b 456 ||| limb m b 464 ||| limb m b 472 ||| limb m b 480 ||| limb m b 488 ||| limb m b 496 ||| limb m b 504)).advancePC
  obtain ⟨step35,H36⟩ := logicalStep ha (s := s35) H35 6 (v ||| (limb m b 408 <<< 32) ||| limb m b 416 ||| limb m b 424 ||| limb m b 432 ||| limb m b 440 ||| limb m b 456 ||| limb m b 464 ||| limb m b 472 ||| limb m b 480 ||| limb m b 488 ||| limb m b 496 ||| limb m b 504)
    (by decide) (by decide) (mergeWord) rfl (by
      rw [mergeStep]; simp (config := {decide := true}) only [s35, s34, getNext, getPutSame, getPutOther, getPc, getPS, limb] <;> rfl)
    (Event.mk.injEq .. |>.mpr ⟨H35.pc,H35.sp,rfl,rfl⟩) rfl rfl
  obtain ⟨step36,H37⟩ := readStep ha (s := s36) H36 7 5 512 (b+512)
    (by decide) (by decide) rfl (by simp (config := {decide := true}) only [s36, s35, s34, s33, s32, s31, s30, s29, s28, s27, s26, s25, s24, s23, s22, s21, s20, s19, s18, s17, s16, s15, s14, s13, s12, getNext, getPutSame, getPutOther, getPc, getPS, ptr, ← BitVec.ofNat_add] <;> rfl)
    (fun _ hj => (hs.sub (by omega) (by omega) : Inside a (b+512) 8).read he hj)
  let s37 := (put s36 7 (addr (u64At m (b+512)))).advancePC
  let s38 := (put s37 6 (v ||| (limb m b 408 <<< 32) ||| limb m b 416 ||| limb m b 424 ||| limb m b 432 ||| limb m b 440 ||| limb m b 456 ||| limb m b 464 ||| limb m b 472 ||| limb m b 480 ||| limb m b 488 ||| limb m b 496 ||| limb m b 504 ||| limb m b 512)).advancePC
  obtain ⟨step37,H38⟩ := logicalStep ha (s := s37) H37 6 (v ||| (limb m b 408 <<< 32) ||| limb m b 416 ||| limb m b 424 ||| limb m b 432 ||| limb m b 440 ||| limb m b 456 ||| limb m b 464 ||| limb m b 472 ||| limb m b 480 ||| limb m b 488 ||| limb m b 496 ||| limb m b 504 ||| limb m b 512)
    (by decide) (by decide) (mergeWord) rfl (by
      rw [mergeStep]; simp (config := {decide := true}) only [s37, s36, getNext, getPutSame, getPutOther, getPc, getPS, limb] <;> rfl)
    (Event.mk.injEq .. |>.mpr ⟨H37.pc,H37.sp,rfl,rfl⟩) rfl rfl
  obtain ⟨step38,H39⟩ := readStep ha (s := s38) H38 7 5 520 (b+520)
    (by decide) (by decide) rfl (by simp (config := {decide := true}) only [s38, s37, s36, s35, s34, s33, s32, s31, s30, s29, s28, s27, s26, s25, s24, s23, s22, s21, s20, s19, s18, s17, s16, s15, s14, s13, s12, getNext, getPutSame, getPutOther, getPc, getPS, ptr, ← BitVec.ofNat_add] <;> rfl)
    (fun _ hj => (hs.sub (by omega) (by omega) : Inside a (b+520) 8).read he hj)
  let s39 := (put s38 7 (addr (u64At m (b+520)))).advancePC
  let s40 := (put s39 6 (v ||| (limb m b 408 <<< 32) ||| limb m b 416 ||| limb m b 424 ||| limb m b 432 ||| limb m b 440 ||| limb m b 456 ||| limb m b 464 ||| limb m b 472 ||| limb m b 480 ||| limb m b 488 ||| limb m b 496 ||| limb m b 504 ||| limb m b 512 ||| limb m b 520)).advancePC
  obtain ⟨step39,H40⟩ := logicalStep ha (s := s39) H39 6 (v ||| (limb m b 408 <<< 32) ||| limb m b 416 ||| limb m b 424 ||| limb m b 432 ||| limb m b 440 ||| limb m b 456 ||| limb m b 464 ||| limb m b 472 ||| limb m b 480 ||| limb m b 488 ||| limb m b 496 ||| limb m b 504 ||| limb m b 512 ||| limb m b 520)
    (by decide) (by decide) (mergeWord) rfl (by
      rw [mergeStep]; simp (config := {decide := true}) only [s39, s38, getNext, getPutSame, getPutOther, getPc, getPS, limb] <;> rfl)
    (Event.mk.injEq .. |>.mpr ⟨H39.pc,H39.sp,rfl,rfl⟩) rfl rfl
  obtain ⟨step40,H41⟩ := readStep ha (s := s40) H40 7 5 536 (b+536)
    (by decide) (by decide) rfl (by simp (config := {decide := true}) only [s40, s39, s38, s37, s36, s35, s34, s33, s32, s31, s30, s29, s28, s27, s26, s25, s24, s23, s22, s21, s20, s19, s18, s17, s16, s15, s14, s13, s12, getNext, getPutSame, getPutOther, getPc, getPS, ptr, ← BitVec.ofNat_add] <;> rfl)
    (fun _ hj => (hs.sub (by omega) (by omega) : Inside a (b+536) 8).read he hj)
  let s41 := (put s40 7 (addr (u64At m (b+536)))).advancePC
  let s42 := (put s41 6 (v ||| (limb m b 408 <<< 32) ||| limb m b 416 ||| limb m b 424 ||| limb m b 432 ||| limb m b 440 ||| limb m b 456 ||| limb m b 464 ||| limb m b 472 ||| limb m b 480 ||| limb m b 488 ||| limb m b 496 ||| limb m b 504 ||| limb m b 512 ||| limb m b 520 ||| limb m b 536)).advancePC
  obtain ⟨step41,H42⟩ := logicalStep ha (s := s41) H41 6 (v ||| (limb m b 408 <<< 32) ||| limb m b 416 ||| limb m b 424 ||| limb m b 432 ||| limb m b 440 ||| limb m b 456 ||| limb m b 464 ||| limb m b 472 ||| limb m b 480 ||| limb m b 488 ||| limb m b 496 ||| limb m b 504 ||| limb m b 512 ||| limb m b 520 ||| limb m b 536)
    (by decide) (by decide) (mergeWord) rfl (by
      rw [mergeStep]; simp (config := {decide := true}) only [s41, s40, getNext, getPutSame, getPutOther, getPc, getPS, limb] <;> rfl)
    (Event.mk.injEq .. |>.mpr ⟨H41.pc,H41.sp,rfl,rfl⟩) rfl rfl
  let s43 := (put s42 8 (50)).advancePC
  obtain ⟨step42,H43⟩ := logicalStep ha (s := s42) H42 8 (50)
    (by decide) (by decide) (movZ 8 50) rfl (by
      exact movZStep ..)
    (Event.mk.injEq .. |>.mpr ⟨H42.pc,H42.sp,rfl,rfl⟩) rfl rfl
  have rest : Runs e m a s43 (loopLog e b tail 50) := by
    apply iterate he ha mode tail 49 b (suffix m b v) (by decide)
      (hs.sub (by omega) (by omega)) s43 H43
    · simp (config := {decide := true}) only [s43, s42, s41, s40, s39, s38, s37, s36, s35, s34, s33, s32, s31, s30, s29, s28, s27, s26, s25, s24, s23, s22, s21, s20, s19, s18, s17, s16, s15, s14, s13, s12, getNext, getPutSame, getPutOther, getPc, getPS, ptr] <;> rfl
    · simp (config := {decide := true}) only [s43, s42, getNext, getPutSame, getPutOther, getPc, getPS, suffix] <;> rfl
    · simp (config := {decide := true}) only [s43, s42, s41, s40, s39, s38, s37, s36, s35, s34, s33, s32, s31, s30, s29, s28, s27, s26, s25, s24, s23, s22, s21, s20, s19, s18, s17, s16, s15, s14, s13, s12, getNext, getPutSame, getPutOther, getPc, getPS, md] <;> rfl
    · simp (config := {decide := true}) only [s43, getNext, getPutSame, getPutOther, getPc, getPS] <;> rfl
    · simp (config := {decide := true}) only [s43, s42, s41, s40, s39, s38, s37, s36, s35, s34, s33, s32, s31, s30, s29, s28, s27, s26, s25, s24, s23, s22, s21, s20, s19, s18, s17, s16, s15, s14, s13, s12, getNext, getPutSame, getPutOther, getPc, getPS, body] <;> rfl
    · exact next
  obtain ⟨f,walk,post⟩ := rest
  exact ⟨f,step11 _ _ (step12 _ _ (step13 _ _ (step14 _ _ (step15 _ _ (step16 _ _ (step17 _ _ (step18 _ _ (step19 _ _ (step20 _ _ (step21 _ _ (step22 _ _ (step23 _ _ (step24 _ _ (step25 _ _ (step26 _ _ (step27 _ _ (step28 _ _ (step29 _ _ (step30 _ _ (step31 _ _ (step32 _ _ (step33 _ _ (step34 _ _ (step35 _ _ (step36 _ _ (step37 _ _ (step38 _ _ (step39 _ _ (step40 _ _ (step41 _ _ (step42 _ _ (walk)))))))))))))))))))))))))))))))),post⟩

private theorem positive {e : Env} {m : Lantern.Reference.Memory} {a : Args}
    (he : Entry m a) (ha : admitted e m a) (s57 : State) (H57 : Ready e a 57 s57)
    (hit : ref m a = 1) : Runs e m a s57 (quiet e 57 :: doneLog e a) := by
  let s58 := (put s57 4 (1)).advancePC
  obtain ⟨step57,H58⟩ := logicalStep ha (s := s57) H57 4 (1)
    (by decide) (by decide) (movZ 4 1) rfl (by
      exact movZStep ..)
    (Event.mk.injEq .. |>.mpr ⟨H57.pc,H57.sp,rfl,rfl⟩) rfl rfl
  obtain ⟨f,walk,post⟩ := publishFlag he ha s58 H58 1 (by decide) (by simp (config := {decide := true}) only [s58, getNext, getPutSame, getPutOther, getPc, getPS] <;> rfl) hit
  exact ⟨f,step57 _ _ (walk),post⟩

private theorem complete {e : Env} {m : Lantern.Reference.Memory} {a : Args}
    (he : Entry m a) (ha : admitted e m a) (hh : headerFold m a = 0)
    (s48 : State) (H48 : Ready e a 48 s48) (md : get s48 4 = 1)
    (val : get s48 6 = payloadFold m a) :
    Runs e m a s48 (quiet e 48 :: if payloadFold m a = 0 then
      quiet e 49 :: quiet e 55 :: quiet e 56 :: doneLog e a else quiet e 57 :: doneLog e a) := by
  have step48 : Fragment e s48
      (if payloadFold m a ≠ 0 then s48.setPC (s48.pc+(36)) else s48.advancePC) (quiet e 48) :=
    one (s := s48) (i := ⟨48,by decide⟩) ha.1 (H48.mem.symm ▸ ha.2.loaded) H48.running H48.pc
      rfl rfl (by
        change (if !(get s48 6 == 0) then s48.setPC (s48.pc+(36)) else s48.advancePC) = _
        simp only [val, Bool.not_eq_true', beq_eq_false_iff_ne] <;> rfl)
      (Event.mk.injEq .. |>.mpr ⟨H48.pc,H48.sp,rfl,rfl⟩)
  by_cases h : payloadFold m a = 0
  case neg =>
    rw [ite_eq_right h]
    rw [ite_eq_left (h)] at step48
    let s57 := s48.setPC (s48.pc+(36))
    have H57 : Ready e a 57 s57 := H48.jump (36) (by decide)
    obtain ⟨f,walk,post⟩ := positive he ha s57 H57 (by rw [equation he,ite_eq_left hh,ite_eq_right h])
    exact ⟨f,step48 _ _ (walk),post⟩
  rw [ite_eq_left h]
  rw [ite_eq_right (fun hn => hn h)] at step48
  let s49 := s48.advancePC
  have H49 : Ready e a 49 s49 := H48.follow
  have md1 : get s49 4 = 1 := md
  have step49 : Fragment e s49
      (if (1#64) ≠ 0 then s49.setPC (s49.pc+(24)) else s49.advancePC) (quiet e 49) :=
    one (s := s49) (i := ⟨49,by decide⟩) ha.1 (H49.mem.symm ▸ ha.2.loaded) H49.running H49.pc
      rfl rfl (by
        change (if !(get s49 4 == 0) then s49.setPC (s49.pc+(24)) else s49.advancePC) = _
        simp only [md1, Bool.not_eq_true', beq_eq_false_iff_ne] <;> rfl)
      (Event.mk.injEq .. |>.mpr ⟨H49.pc,H49.sp,rfl,rfl⟩)
  rw [ite_eq_left (by decide)] at step49
  let s55 := s49.setPC (s49.pc+(24))
  have H55 : Ready e a 55 s55 := H49.jump (24) (by decide)
  let s56 := (put s55 4 (0)).advancePC
  obtain ⟨step55,H56⟩ := logicalStep ha (s := s55) H55 4 (0)
    (by decide) (by decide) (movZ 4 0) rfl (by
      exact movZStep ..)
    (Event.mk.injEq .. |>.mpr ⟨H55.pc,H55.sp,rfl,rfl⟩) rfl rfl
  let s58 := s56.setPC (s56.pc+8)
  have H58 : Ready e a 58 s58 := H56.jump 8 (by decide)
  have step56 : Fragment e s56 s58 (quiet e 56) :=
    one (s := s56) (i := ⟨56,by decide⟩) ha.1 (H56.mem.symm ▸ ha.2.loaded) H56.running H56.pc
      rfl rfl rfl (Event.mk.injEq .. |>.mpr ⟨H56.pc,H56.sp,rfl,rfl⟩)
  obtain ⟨f,walk,post⟩ := show Runs e m a s55 (quiet e 55 :: quiet e 56 :: doneLog e a) from by
    obtain ⟨f,walk,post⟩ := publishFlag he ha s58 H58 0 (by decide) (by simp (config := {decide := true}) only [s56, getNext, getPutSame, getPutOther, getPc, getPS, s58] <;> rfl) (by rw [equation he,ite_eq_left hh,ite_eq_left h])
    exact ⟨f,step55 _ _ (step56 _ _ (walk)),post⟩
  exact ⟨f,step48 _ _ (step49 _ _ (walk)),post⟩

private theorem second {e : Env} {m : Lantern.Reference.Memory} {a : Args}
    (he : Entry m a) (ha : admitted e m a) (hh : headerFold m a = 0)
    (s50 : State) (H50 : Ready e a 50 s50) (body : get s50 1 = addr a.body) :
    Runs e m a s50 (secondLog e m a) := by
  unfold secondLog
  obtain ⟨step50,H51⟩ := readStep ha (s := s50) H50 5 1 (payloadPart a.preset) (a.body+payloadPart a.preset)
    (by decide) (by decide) rfl (by rw [body,← BitVec.ofNat_add])
    (fun _ hj => (pptr he).read he hj)
  let s51 := (put s50 5 (addr (u64At m (a.body+payloadPart a.preset)))).advancePC
  let s52 := (put s51 5 (addr (payloadBase m a))).advancePC
  obtain ⟨step51,H52⟩ := logicalStep ha (s := s51) H51 5 (addr (payloadBase m a))
    (by decide) (by decide) (regOp .ADD (r 5) (r 1) (r 5)) rfl (by
      rw [addRegStep]; simp (config := {decide := true}) only [s51, getNext, getPutSame, getPutOther, getPc, getPS, body, payloadBase, payloadOffset, BitVec.ofNat_add] <;> rfl)
    (Event.mk.injEq .. |>.mpr ⟨H51.pc,H51.sp,rfl,rfl⟩) rfl rfl
  let s53 := (put s52 4 (1)).advancePC
  obtain ⟨step52,H53⟩ := logicalStep ha (s := s52) H52 4 (1)
    (by decide) (by decide) (movZ 4 1) rfl (by
      exact movZStep ..)
    (Event.mk.injEq .. |>.mpr ⟨H52.pc,H52.sp,rfl,rfl⟩) rfl rfl
  let s54 := (put s53 6 (0)).advancePC
  obtain ⟨step53,H54⟩ := logicalStep ha (s := s53) H53 6 (0)
    (by decide) (by decide) (movZ 6 0) rfl (by
      exact movZStep ..)
    (Event.mk.injEq .. |>.mpr ⟨H53.pc,H53.sp,rfl,rfl⟩) rfl rfl
  let s11 := s54.setPC (s54.pc+(-172))
  have step54 : Fragment e s54 s11 (quiet e 54) :=
    one (s := s54) (i := ⟨54,by decide⟩) ha.1 (H54.mem.symm ▸ ha.2.loaded) H54.running H54.pc
      rfl rfl rfl (Event.mk.injEq .. |>.mpr ⟨H54.pc,H54.sp,rfl,rfl⟩)
  have H11 : Ready e a 11 s11 := H54.jump (-172) (by decide)
  have rest : Runs e m a s11 (suffixLog e (payloadBase m a)
      (quiet e 48 :: if payloadFold m a = 0 then quiet e 49 :: quiet e 55 :: quiet e 56 :: doneLog e a else quiet e 57 :: doneLog e a)) := by
    apply sweep he ha 1 _ (payloadBase m a) 0 (pspan he) s11 H11
    · simp (config := {decide := true}) only [s54, s53, s52, s51, getNext, getPutSame, getPutOther, getPc, getPS, body, s11] <;> rfl
    · simp (config := {decide := true}) only [s54, s53, s52, s51, getNext, getPutSame, getPutOther, getPc, getPS, body, s11] <;> rfl
    · simp (config := {decide := true}) only [s54, s53, s52, s51, getNext, getPutSame, getPutOther, getPc, getPS, body, s11] <;> rfl
    · simp (config := {decide := true}) only [s54, s53, s52, s51, getNext, getPutSame, getPutOther, getPc, getPS, body, s11] <;> rfl
    · exact fun t ht md _ val => complete he ha hh t ht md val
  obtain ⟨f,walk,post⟩ := rest
  exact ⟨f,step50 _ _ (step51 _ _ (step52 _ _ (step53 _ _ (step54 _ _ (walk))))),post⟩

private theorem first {e : Env} {m : Lantern.Reference.Memory} {a : Args}
    (he : Entry m a) (ha : admitted e m a)
    (s48 : State) (H48 : Ready e a 48 s48) (md : get s48 4 = 0)
    (body : get s48 1 = addr a.body) (val : get s48 6 = headerFold m a) :
    Runs e m a s48 (quiet e 48 :: if headerFold m a = 0 then
      quiet e 49 :: secondLog e m a else quiet e 57 :: doneLog e a) := by
  have step48 : Fragment e s48
      (if headerFold m a ≠ 0 then s48.setPC (s48.pc+(36)) else s48.advancePC) (quiet e 48) :=
    one (s := s48) (i := ⟨48,by decide⟩) ha.1 (H48.mem.symm ▸ ha.2.loaded) H48.running H48.pc
      rfl rfl (by
        change (if !(get s48 6 == 0) then s48.setPC (s48.pc+(36)) else s48.advancePC) = _
        simp only [val, Bool.not_eq_true', beq_eq_false_iff_ne] <;> rfl)
      (Event.mk.injEq .. |>.mpr ⟨H48.pc,H48.sp,rfl,rfl⟩)
  by_cases h : headerFold m a = 0
  case neg =>
    rw [ite_eq_right h]
    rw [ite_eq_left (h)] at step48
    let s57 := s48.setPC (s48.pc+(36))
    have H57 : Ready e a 57 s57 := H48.jump (36) (by decide)
    obtain ⟨f,walk,post⟩ := positive he ha s57 H57 (by rw [equation he,ite_eq_right h])
    exact ⟨f,step48 _ _ (walk),post⟩
  rw [ite_eq_left h]
  rw [ite_eq_right (fun hn => hn h)] at step48
  let s49 := s48.advancePC
  have H49 : Ready e a 49 s49 := H48.follow
  have md0 : get s49 4 = 0 := md
  have step49 : Fragment e s49
      (if (0#64) ≠ 0 then s49.setPC (s49.pc+(24)) else s49.advancePC) (quiet e 49) :=
    one (s := s49) (i := ⟨49,by decide⟩) ha.1 (H49.mem.symm ▸ ha.2.loaded) H49.running H49.pc
      rfl rfl (by
        change (if !(get s49 4 == 0) then s49.setPC (s49.pc+(24)) else s49.advancePC) = _
        simp only [md0, Bool.not_eq_true', beq_eq_false_iff_ne] <;> rfl)
      (Event.mk.injEq .. |>.mpr ⟨H49.pc,H49.sp,rfl,rfl⟩)
  rw [ite_eq_right (by decide)] at step49
  let s50 := s49.advancePC
  have H50 : Ready e a 50 s50 := H49.follow
  obtain ⟨f,walk,post⟩ := second he ha h s50 H50 body
  exact ⟨f,step48 _ _ (step49 _ _ (walk)),post⟩
theorem execution (e : Env) (m : Lantern.Reference.Memory) (a : Args)
    (he : Entry m a) (ha : admitted e m a) :
    Runs e m a e.state (footprint e m a) := by
  let s0 := e.state
  have H0 : Ready e a 0 s0 :=
    ⟨by simpa [s0,pcAt,ha.1.offset] using ha.2.pc,ha.2.running,rfl,rfl,rfl,
      ha.2.argRegs 0 (by simp [argsList]),ha.2.argRegs 2 (by simp [argsList]),fun _ _ _ => rfl⟩
  have body : get s0 1 = addr a.body := ha.2.argRegs 1 (by simp [argsList])
  unfold footprint
  let s1 := (put s0 5 ((BitVec.ofNat 16 (headerPart a.preset)).setWidth 64)).advancePC
  obtain ⟨step0,H1⟩ := logicalStep ha (s := s0) H0 5 ((BitVec.ofNat 16 (headerPart a.preset)).setWidth 64)
    (by decide) (by decide) (movZ 5 (BitVec.ofNat 16 (headerPart a.preset))) rfl (by
      exact movZStep ..)
    (Event.mk.injEq .. |>.mpr ⟨H0.pc,H0.sp,rfl,rfl⟩) rfl rfl
  let s2 := (put s1 5 (addr (headerPart a.preset))).advancePC
  obtain ⟨step1,H2⟩ := logicalStep ha (s := s1) H1 5 (addr (headerPart a.preset))
    (by decide) (by decide) (high a.preset) rfl (by
      change (put s1 5 ((get s1 5 &&& ~~~(0xffff#64 <<< 16)) |||
        ((BitVec.ofNat 16 (headerPart a.preset / 65536)).setWidth 64 <<< 16))).advancePC = _
      simp only [s1,getNext,getPutSame _ 5 _ (by decide)]
      cases a.preset <;> rfl)
    (Event.mk.injEq .. |>.mpr ⟨H1.pc,H1.sp,rfl,rfl⟩) rfl rfl
  let s3 := (put s2 5 (addr (a.state+headerPart a.preset))).advancePC
  obtain ⟨step2,H3⟩ := logicalStep ha (s := s2) H2 5 (addr (a.state+headerPart a.preset))
    (by decide) (by decide) (regOp .ADD (r 5) (r 0) (r 5)) rfl (by
      rw [addRegStep,H2.right]; simp (config := {decide := true}) only [s2, getNext, getPutSame, getPutOther, getPc, getPS, ← BitVec.ofNat_add] <;> rfl)
    (Event.mk.injEq .. |>.mpr ⟨H2.pc,H2.sp,rfl,rfl⟩) rfl rfl
  obtain ⟨step3,H4⟩ := readStep ha (s := s3) H3 5 5 0 (a.state + headerPart a.preset)
    (by decide) (by decide) rfl (by simp (config := {decide := true}) only [s3, getNext, getPutSame, getPutOther, getPc, getPS, BitVec.add_zero] <;> rfl)
    (fun _ hj => (hptr he).read he hj)
  let s4 := (put s3 5 (addr (u64At m (a.state + headerPart a.preset)))).advancePC
  let s5 := (put s4 5 (addr (hbase m a))).advancePC
  obtain ⟨step4,H5⟩ := logicalStep ha (s := s4) H4 5 (addr (hbase m a))
    (by decide) (by decide) (regOp .ADD (r 5) (r 0) (r 5)) rfl (by
      rw [addRegStep,H4.right]; simp (config := {decide := true}) only [s4, getNext, getPutSame, getPutOther, getPc, getPS, ← BitVec.ofNat_add] <;> rfl)
    (Event.mk.injEq .. |>.mpr ⟨H4.pc,H4.sp,rfl,rfl⟩) rfl rfl
  let s6 := (put s5 4 (0)).advancePC
  obtain ⟨step5,H6⟩ := logicalStep ha (s := s5) H5 4 (0)
    (by decide) (by decide) (movZ 4 0) rfl (by
      exact movZStep ..)
    (Event.mk.injEq .. |>.mpr ⟨H5.pc,H5.sp,rfl,rfl⟩) rfl rfl
  obtain ⟨step6,H7⟩ := readStep ha (s := s6) H6 6 5 528 (hbase m a+528)
    (by decide) (by decide) rfl (by simp (config := {decide := true}) only [s6, s5, getNext, getPutSame, getPutOther, getPc, getPS, ← BitVec.ofNat_add] <;> rfl)
    (fun _ hj => ((hspan he).sub (by omega) (by omega) : Inside a (hbase m a+528) 8).read he hj)
  let s7 := (put s6 6 (addr (u64At m (hbase m a+528)))).advancePC
  obtain ⟨step7,H8⟩ := readStep ha (s := s7) H7 7 5 544 (hbase m a+544)
    (by decide) (by decide) rfl (by simp (config := {decide := true}) only [s7, s6, s5, getNext, getPutSame, getPutOther, getPc, getPS, ← BitVec.ofNat_add] <;> rfl)
    (fun _ hj => ((hspan he).sub (by omega) (by omega) : Inside a (hbase m a+544) 8).read he hj)
  let s8 := (put s7 7 (addr (u64At m (hbase m a+544)))).advancePC
  let s9 := (put s8 6 (limb m (hbase m a) 528 ||| limb m (hbase m a) 544)).advancePC
  obtain ⟨step8,H9⟩ := logicalStep ha (s := s8) H8 6 (limb m (hbase m a) 528 ||| limb m (hbase m a) 544)
    (by decide) (by decide) (mergeWord) rfl (by
      rw [mergeStep]; simp (config := {decide := true}) only [s8, s7, getNext, getPutSame, getPutOther, getPc, getPS, limb] <;> rfl)
    (Event.mk.injEq .. |>.mpr ⟨H8.pc,H8.sp,rfl,rfl⟩) rfl rfl
  obtain ⟨step9,H10⟩ := readStep ha (s := s9) H9 7 5 552 (hbase m a+552)
    (by decide) (by decide) rfl (by simp (config := {decide := true}) only [s9, s8, s7, s6, s5, getNext, getPutSame, getPutOther, getPc, getPS, ← BitVec.ofNat_add] <;> rfl)
    (fun _ hj => ((hspan he).sub (by omega) (by omega) : Inside a (hbase m a+552) 8).read he hj)
  let s10 := (put s9 7 (addr (u64At m (hbase m a+552)))).advancePC
  let s11 := (put s10 6 (seed m (hbase m a))).advancePC
  obtain ⟨step10,H11⟩ := logicalStep ha (s := s10) H10 6 (seed m (hbase m a))
    (by decide) (by decide) (mergeWord) rfl (by
      rw [mergeStep]; simp (config := {decide := true}) only [s10, s9, getNext, getPutSame, getPutOther, getPc, getPS, limb, seed] <;> rfl)
    (Event.mk.injEq .. |>.mpr ⟨H10.pc,H10.sp,rfl,rfl⟩) rfl rfl
  have rest : Runs e m a s11 (suffixLog e (hbase m a)
      (quiet e 48 :: if headerFold m a = 0 then quiet e 49 :: secondLog e m a else quiet e 57 :: doneLog e a)) := by
    apply sweep he ha 0 _ (hbase m a) (seed m (hbase m a))
      ((hspan he).sub (by omega) (by omega)) s11 H11
    · simp (config := {decide := true}) only [s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, getNext, getPutSame, getPutOther, getPc, getPS, body] <;> rfl
    · simp (config := {decide := true}) only [s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, getNext, getPutSame, getPutOther, getPc, getPS, body] <;> rfl
    · simp (config := {decide := true}) only [s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, getNext, getPutSame, getPutOther, getPc, getPS, body] <;> rfl
    · simp (config := {decide := true}) only [s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, getNext, getPutSame, getPutOther, getPc, getPS, body] <;> rfl
    · exact first he ha
  obtain ⟨f,walk,post⟩ := rest
  exact ⟨f,step0 _ _ (step1 _ _ (step2 _ _ (step3 _ _ (step4 _ _ (step5 _ _ (step6 _ _ (step7 _ _ (step8 _ _ (step9 _ _ (step10 _ _ (walk))))))))))),post⟩
structure Safe (e : Env) (a : Args) (l : List Event) (fuel : Nat) : Prop where
  sp : ∀ ev ∈ l, ev.low = e.state.sp
  silent : calls e l = []
  accesses : ∀ x ∈ l.flatMap Event.accesses,
    (∃ d, d+8 ≤ 8 ∧ x = ⟨true,addr (a.out+d),8⟩) ∨
      (∃ p, Inside a p 8 ∧ x = ⟨false,addr p,8⟩)
  steps : l.length ≤ fuel

private theorem Safe.add {e : Env} {a : Args} {l : List Event} {fuel : Nat}
    (h : Safe e a l fuel) (i : Nat) (xs : List DataAccess)
    (ok : ∀ x ∈ xs, (∃ d, d+8 ≤ 8 ∧ x = ⟨true,addr (a.out+d),8⟩) ∨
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
    (h : Safe e a l fuel) (i d : Nat) (ok : d+8 ≤ 8) :
    Safe e a (writeLog e i (a.out+d) :: l) (fuel+1) :=
  h.add i _ (fun _ hx => Or.inl ⟨d,ok,List.mem_singleton.mp hx⟩)


private theorem Safe.read {e : Env} {a : Args} {l : List Event} {fuel : Nat}
    (h : Safe e a l fuel) (i : Nat) {p : Nat} (ok : Inside a p 8) :
    Safe e a (readLog e i p :: l) (fuel+1) :=
  h.add i _ (fun _ hx => Or.inr ⟨p,ok,List.mem_singleton.mp hx⟩)
private theorem Safe.raise {e : Env} {a : Args} {l : List Event} {u v : Nat}
    (h : Safe e a l u) (le : u ≤ v) : Safe e a l v :=
  ⟨h.sp,h.silent,h.accesses,Nat.le_trans h.steps le⟩


private theorem loopSafe {e : Env} {a : Args} {tail : List Event} {u : Nat}
    (ht : Safe e a tail u) (b n : Nat) (hs : Inside a b (8+8*n)) :
    Safe e a (loopLog e b tail n) (u+5*n) := by
  induction n generalizing b with
  | zero => simpa [loopLog] using ht
  | succ n ih =>
    rw [loopLog]
    have r := ih (b+8) (hs.sub (by omega) (by omega))
    exact ((((((r.skip 47).skip 46).skip 45).skip 44).read 43
      (hs.sub (by omega) (by omega) : Inside a (b+8) 8))).raise (by omega)

private theorem suffixSafe {e : Env} {a : Args} {tail : List Event} {u : Nat}
    (ht : Safe e a tail u) {b : Nat} (hs : Inside a b 544) :
    Safe e a (suffixLog e b tail) (u+282) := by
  have r := loopSafe ht b 50 (hs.sub (by omega) (by omega))
  exact ((((((((((((((((((((((((((((((((r.skip 42).skip 41).read 40
      (hs.sub (by omega) (by omega) : Inside a (b+536) 8)).skip 39).read 38
      (hs.sub (by omega) (by omega) : Inside a (b+520) 8)).skip 37).read 36
      (hs.sub (by omega) (by omega) : Inside a (b+512) 8)).skip 35).read 34
      (hs.sub (by omega) (by omega) : Inside a (b+504) 8)).skip 33).read 32
      (hs.sub (by omega) (by omega) : Inside a (b+496) 8)).skip 31).read 30
      (hs.sub (by omega) (by omega) : Inside a (b+488) 8)).skip 29).read 28
      (hs.sub (by omega) (by omega) : Inside a (b+480) 8)).skip 27).read 26
      (hs.sub (by omega) (by omega) : Inside a (b+472) 8)).skip 25).read 24
      (hs.sub (by omega) (by omega) : Inside a (b+464) 8)).skip 23).read 22
      (hs.sub (by omega) (by omega) : Inside a (b+456) 8)).skip 21).read 20
      (hs.sub (by omega) (by omega) : Inside a (b+440) 8)).skip 19).read 18
      (hs.sub (by omega) (by omega) : Inside a (b+432) 8)).skip 17).read 16
      (hs.sub (by omega) (by omega) : Inside a (b+424) 8)).skip 15).read 14
      (hs.sub (by omega) (by omega) : Inside a (b+416) 8)).skip 13).skip 12).read 11
      (hs.sub (by omega) (by omega) : Inside a (b+408) 8))

theorem safety (e : Env) (m : Lantern.Reference.Memory) (a : Args) (he : Entry m a) :
    Safe e a (footprint e m a) (stepBound m a) := by
  have nil : Safe e a [] 0 := ⟨by simp,rfl,by simp,by simp⟩
  have pub : Safe e a (doneLog e a) 3 := ((nil.skip 60).skip 59).out 58 0 (by decide)
  have second : Safe e a (secondLog e m a) 294 := by
    have endp : Safe e a (quiet e 48 :: if payloadFold m a = 0 then
        quiet e 49 :: quiet e 55 :: quiet e 56 :: doneLog e a else quiet e 57 :: doneLog e a) 7 := by
      split
      · exact (((pub.skip 56).skip 55).skip 49).skip 48
      · exact ((pub.skip 57).skip 48).raise (by decide)
    have r := suffixSafe endp (pspan he)
    exact (((((r.skip 54).skip 53).skip 52).skip 51).read 50 (pptr he))
  have endh : Safe e a (quiet e 48 :: if headerFold m a = 0 then
      quiet e 49 :: secondLog e m a else quiet e 57 :: doneLog e a) 296 := by
    split
    · exact (second.skip 49).skip 48
    · exact ((pub.skip 57).skip 48).raise (by decide)
  have r := suffixSafe endh (b := hbase m a) ((hspan he).sub (by omega) (by omega))
  exact ((((((((((((r.skip 10).read 9
      ((hspan he).sub (by omega) (by omega) : Inside a (hbase m a+552) 8)).skip 8).read 7
      ((hspan he).sub (by omega) (by omega) : Inside a (hbase m a+544) 8)).read 6
      ((hspan he).sub (by omega) (by omega) : Inside a (hbase m a+528) 8)).skip 5).skip 4).read 3 (hptr he)).skip 2).skip 1).skip 0)).raise (by unfold stepBound;decide)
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
  obtain ⟨h,p,u,v⟩ := same he hm
  have loop (b n : Nat) (l : List Event) : loopLog e₁ b l n = loopLog e₂ b l n := by
    induction n generalizing b with
    | zero => rfl
    | succ n ih => simp only [loopLog,ih,quiet,readLog,pcAt,hp.1,hp.2.2.2.2.2.1]
  simp only [footprint,secondLog,doneLog,suffixLog,h,p,u,v,loop,readLog,writeLog,quiet,pcAt,
    hp.1,hp.2.2.2.2.2.1]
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

abbrev ControlTrace := Lantern.Reference.ExecutionEnabled.ControlTrace machine controlExecution

theorem controlTrace : ControlTrace := by
  intro e₁ e₂ m₁ m₂ a f₁ f₂ pcs₁ pcs₂ he₁ he₂ ha₁ ha₂ hp hm ex₁ ex₂
  obtain ⟨_, hw₁, _⟩ := execution e₁ m₁ a he₁ ha₁
  obtain ⟨_, hw₂, _⟩ := execution e₂ m₂ a he₂ ha₂
  obtain ⟨t₁, hx₁, rfl⟩ := ex₁
  obtain ⟨t₂, hx₂, rfl⟩ := ex₂
  rw [(DWalk.unique hx₁ hw₁).2, (DWalk.unique hx₂ hw₂).2]
  exact congrArg (List.map Event.pc) (sameLog he₁ hp hm)

private def sampleArgs : Args := ⟨⟨.minimal, 0x2000038, 0x2100000, 0x2a98⟩, 0x2020000, 0x3b8⟩
private def sampleBase : Lantern.Reference.Address := 0x37b040
private def sampleProg : Program := .ofWords sampleBase (words .minimal).toList
private def sampleData (p : Lantern.Reference.Address) : BitVec 8 :=
  if p = 0x2000038 then 152 else
  if p = 0x2000039 then 42 else
  if p = 0x2002890 then 104 else
  if p = 0x2002891 then 40 else
  if p = 0x2002898 then 1 else
  if p = 0x20028a0 then 48 else
  if p = 0x20028a1 then 2 else
  if p = 0x2002a60 then 48 else
  if p = 0x2002a61 then 2 else
  if p = 0x2020000 then 184 else
  if p = 0x2020001 then 3 else
  if p = 0x2020188 then 152 else
  if p = 0x2020189 then 1 else
  if p = 0x2020190 then 1 else
  if p = 0x2020198 then 32 else
  if p = 0x2020199 then 2 else
  0
private def sampleMem : Arm64.Memory := {
  cells := fun p => if sampleBase.toNat ≤ p.toNat ∧ p.toNat < sampleBase.toNat + 244 then
    some (some Perm.rx, (sampleProg).code[(p - sampleBase).toNat]!)
    else some (some Perm.rw, sampleData p)
}
private def sampleEnv : Env := {
  state := {
    pc := sampleBase
    sp := 0x3000000
    regs := ((RegFile.empty.write 0 (addr sampleArgs.state)).write 1 (addr sampleArgs.body)).write 2 (addr sampleArgs.out)
    mem := (sampleMem)
    status := .Running
  }
  prog := (sampleProg)
  base := sampleBase
  textBytes := 244
  calleeName := fun _ => ""
  mkEvent := event
  stackBytes := 0
  entryOffset := 0
}

private theorem sampleLoaded : (sampleProg).CodeLoaded (sampleMem) := by
  unfold Program.CodeLoaded
  refine ⟨by decide, by decide, ?_⟩
  intro i hi
  change i < 244 at hi
  have hp : (sampleBase + addr i).toNat = 0x37b040 + i := by
    rw [BitVec.toNat_add, BitVec.toNat_ofNat, show sampleBase.toNat = 0x37b040 from rfl,
      Nat.mod_eq_of_lt (by omega : i < 2 ^ 64), Nat.mod_eq_of_lt (by omega)]
  have hi' : (sampleBase + addr i - sampleBase).toNat = i := by
    rw [show sampleBase + addr i - sampleBase = addr i by bv_omega]
    rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]
  have hc : (sampleMem).cells (sampleBase + addr i) = some (some Perm.rx, (sampleProg).code[i]) := by
    simp only [sampleMem, hp, show sampleBase.toNat = 0x37b040 from rfl, hi']
    rw [ite_eq_left (by omega : 0x37b040 ≤ 0x37b040 + i ∧ 0x37b040 + i < 0x37b040 + 244),
      getElem!_pos (sampleProg).code i hi]
  change (sampleMem).read8 (sampleBase + addr i) = _ ∧ (sampleMem).perm (sampleBase + addr i) = some Perm.rx ∧
    (sampleMem).isLazyFree (sampleBase + addr i) = false
  simp [Arm64.Memory.read8, Arm64.Memory.perm, Arm64.Memory.isLazyFree, hc] <;> exact ⟨rfl, rfl⟩

private theorem samplePerm (q : Lantern.Reference.Address) (hq : 0x37b040 + 244 ≤ q.toNat) :
    (sampleMem).canRead q 1 = true ∧ (sampleMem).canWrite q 1 = true := by
  have hc : (sampleMem).cells q = some (some Perm.rw, sampleData q) := by
    change (if 0x37b040 ≤ q.toNat ∧ q.toNat < 0x37b040 + 244 then _ else _) = _
    rw [ite_eq_right (by omega : ¬(0x37b040 ≤ q.toNat ∧ q.toNat < 0x37b040 + 244))]
  simp only [Arm64.Memory.canRead, Arm64.Memory.canWrite, Arm64.Memory.allPerm, Arm64.Memory.allNoLazyFree,
    Arm64.Memory.perm, Arm64.Memory.isLazyFree, hc]
  exact ⟨rfl, rfl⟩

theorem nonVacuity : ∃ e m a, contract.entry m a ∧ (machine).admissible e m a := by
  refine ⟨(sampleEnv), (sampleMem).read8, sampleArgs, ?_, ?_⟩
  · change Entry (sampleMem).read8 sampleArgs
    refine ⟨⟨?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_⟩,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_⟩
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
      | 0 | 1 | 2 => rfl
      | _ + 3 => change _ < 3 at hi; omega
    · intro q hq
      change 0x3000000 - 0 ≤ q.toNat ∧ q.toNat < 0x3000000 at hq
      omega
    · intro q hq h
      change 0x2100000 ≤ q.toNat ∧ q.toNat < 0x2100000 + 8 at hq
      change 0x37b040 ≤ q.toNat ∧ q.toNat < 0x37b040 + 244 at h
      omega
    · intro q hq
      change 0x3000000 - 0 ≤ q.toNat ∧ q.toNat < 0x3000000 at hq
      omega
    · intro q hq
      change (0x2000038 ≤ q.toNat ∧ q.toNat < 0x2000038 + 0x2a98) ∨
        (0x2020000 ≤ q.toNat ∧ q.toNat < 0x2020000 + 0x3b8) at hq
      exact ((samplePerm) q (by omega)).1
    · intro q hq
      change 0x2100000 ≤ q.toNat ∧ q.toNat < 0x2100000 + 8 at hq
      exact (samplePerm) q (by omega)


end Lantern.Proofs.ARM64.lantern_is_execution_enabled

namespace Lantern.ARM64.lantern_is_execution_enabled

abbrev machine := Lantern.Proofs.ARM64.lantern_is_execution_enabled.machine
abbrev stepBound := Lantern.Proofs.ARM64.lantern_is_execution_enabled.stepBound

theorem equal : Lantern.Reference.ExecutionEnabled.spec.Equal .arm64 stepBound machine :=
  Lantern.Proofs.ARM64.lantern_is_execution_enabled.equal

theorem publicTrace : Lantern.Reference.ExecutionEnabled.spec.PublicTrace machine :=
  Lantern.Proofs.ARM64.lantern_is_execution_enabled.publicTrace

theorem nonVacuity : ∃ e m a, Lantern.Reference.ExecutionEnabled.spec.entry m a ∧ machine.admissible e m a :=
  Lantern.Proofs.ARM64.lantern_is_execution_enabled.nonVacuity

theorem controlTrace : Lantern.Proofs.ARM64.lantern_is_execution_enabled.ControlTrace :=
  Lantern.Proofs.ARM64.lantern_is_execution_enabled.controlTrace

end Lantern.ARM64.lantern_is_execution_enabled
