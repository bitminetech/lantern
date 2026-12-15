import LanternProofs.ARM64.lantern_seen_size.TailOps
import LanternProofs.ARM64.lantern_store_size.Execution
import LanternReference.GetMaxPayloadGasLimit
import LanternReference.NextForkEpoch
import LanternModels.ARM64.lantern_next_fork_epochImage
import LanternProofs.ARM64.lantern_app_store_slot.Loop

namespace Lantern.ARM64.NextForkEpoch

open Arm64 Lantern.Contract Lantern.Models Lantern.Models.ARM64
open Lantern.Reference Lantern.Reference.NextForkEpoch
open Lantern.Proofs.ARM64.Contract Lantern.Proofs.ARM64.Helpers Lantern.Proofs.ARM64.Helpers.Mem
open Lantern.Proofs.ARM64.lantern_app_store_slot
  (r get put load movZ regOp retInst event loadStep movZStep immOp subResult cmpStep subC subZ addRegStep subRegStep retStep
    getPutSame getPutOther getNext getPc pcAt advancePcAt pcForward)

set_option linter.unusedSimpArgs false
set_option maxHeartbeats 2400000
set_option maxRecDepth 6144

private abbrev contract := spec


abbrev stepBound (m : Lantern.Reference.Memory) (a : Args) := 11*(count m a+a.fork.number)+21

def words (p : Fork) := match p with
  | .phase0 => lantern_next_fork_epoch.words0
  | .altair => lantern_next_fork_epoch.words1
  | .bellatrix => lantern_next_fork_epoch.words2
  | .capella => lantern_next_fork_epoch.words3
  | .deneb => lantern_next_fork_epoch.words4
  | .electra => lantern_next_fork_epoch.words5
  | .fulu => lantern_next_fork_epoch.words6
  | .gloas => lantern_next_fork_epoch.words7

private abbrev field (dst base : Nat) (off : BitVec 64) : Instr :=
  .ldr .W64 .X64 false (r dst) (.Offset (r base) off)
private abbrev absent : Instr := .moveWide .W64 .MOVN (r 3) 0 0

private def publish : Instr := .str .X64 (r 3) (.Offset (r 2) 0)
private abbrev cap : Instr := .condSelect .W64 .CSEL (r 6) (r 6) (r 8) .LS
private abbrev pick : Instr := .condSelect .W64 .CSEL (r 3) (r 8) (r 3) .CC
private abbrev copyCount : Instr := .logicalShift .W64 .ORR (r 6) .xzr (r 4) .LSL 0

def instrs (p : Fork) : Array Instr :=
  #[field 0 0 0, absent, movZ 4 (BitVec.ofNat 16 p.number),
    field 5 1 96, field 6 1 400, movZ 8 (BitVec.ofNat 16 (limit p)),
    regOp .SUBS .xzr (r 6) (r 8), cap, immOp .ADD 7 1 408,
    .cbz .W64 false (r 6) 44, field 8 7 0, regOp .SUBS .xzr (r 8) (r 5),
    .bCond .CC 20, regOp .SUBS .xzr (r 8) (r 0), .bCond .LS 12,
    regOp .SUBS .xzr (r 8) (r 3), pick, immOp .ADD 7 7 16,
    immOp .SUB 6 6 1, .b (-40), .cbz .W64 false (r 4) 24,
    copyCount, movZ 4 0, movZ 5 0,
    immOp .ADD 7 1 16, .b (-64), publish,
    movZ 0 0, retInst]

theorem decoded (p : Fork) (i : Fin 29) : decode (words p)[i.val]! = some (instrs p)[i.val]! := by
  cases p <;> decide +revert

def program (e : Env) (p : Fork) : Program := .ofWords e.base (words p).toList

structure Image (e : Env) (p : Fork) : Prop where
  offset : e.entryOffset = 0
  size : e.textBytes = 116
  prog : e.prog = program e p
  mkEvent : e.mkEvent = event

def admitted (e : Env) (m : Lantern.Reference.Memory) (a : Args) : Prop :=
  Image e a.fork ∧ Admissible (argsList a) 0 (spec.readable m a) (spec.writable m a) e m

def floatingState (s : State) := (s.vregs, s.fpsr)

def machine : Lantern.Contract.Machine Args where
  Env := Env
  Final := State
  admissible := admitted
  stack := stack
  exec := Exec
  returned e f := Returned e f ∧ floatingState f = floatingState e.state
  samePublic := SamePublic

private theorem fetch {e : Env} {p : Fork} (h : Image e p) {s : State}
    (placed : e.prog.CodeLoaded s.mem) {i : Fin 29} (pc : s.pc = pcAt e i.val) :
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

private theorem storeStep (p : Program) (s : State)
    (hc : s.mem.canWrite (get s 2) 8 = true) :
    p.evalInst publish s = (s.setMem (s.mem.write64 (get s 2) (get s 3))).advancePC := by
  change s.mem.canWrite (s.readReg64 (.gpr 2#5)) 8 = true at hc
  simp [Program.evalInst, publish, execInstWithSvc, execStr, checkAddrSPAligned, checkRegSPAligned,
    evalAddrMode, AddrMode.baseReg, MemWidth.bytes, Memory.writeSized, argReg, hc]
  rfl

private theorem codeAfterStore {e : Env} {p : Fork} (h : Image e p) {mem : Arm64.Memory} {out : Nat}
    (hf : Fits out 8) (v : BitVec 64) (apart : ∀ p, Within out 8 p → ¬image e p)
    (hc : e.prog.CodeLoaded mem) : e.prog.CodeLoaded (mem.write64 (addr out) v) := by
  rw [Program.CodeLoaded] at hc ⊢
  obtain ⟨hal, hfit, hcells⟩ := hc
  refine ⟨hal, hfit, fun i hi => ?_⟩
  obtain ⟨hread, hp, hl⟩ := hcells i hi
  have hsize : e.prog.code.length = 116 := by
    rw [h.prog, program, ofWords_code_length]
    cases p <;> decide
  have hbase : e.prog.base = e.base := by rw [h.prog, program]; rfl
  have hout : ¬Within out 8 (e.prog.base + addr i) := fun hw => by
    apply apart _ hw
    rw [hbase, hsize] at hfit
    have hi' : i < 116 := hsize ▸ hi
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

private theorem one {e : Env} {s t : State} {ev : Event} {i : Fin 29}
    {p : Fork} (hi : Image e p) (hc : e.prog.CodeLoaded s.mem) (hr : s.status = .Running)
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
  right : get s 1 = addr a.config
  out : get s 2 = addr a.out
  saved : ∀ k, 18 ≤ k → k ≤ 30 → get s k = get e.state k

def quiet (e : Env) (i : Nat) : Event := ⟨pcAt e i, e.state.sp, [], none⟩


def finishLog (e : Env) (a : Args) : List Event :=
  [⟨pcAt e 26,e.state.sp,[⟨true,addr a.out,8⟩],none⟩, quiet e 27, quiet e 28]

private def Runs (e : Env) (m : Lantern.Reference.Memory) (a : Args) (s : State)
    (n : Nat) (log : List Event) : Prop :=
  ∃ f, DWalk e.prog e.mkEvent 0 s f log ∧ machine.returned e f ∧
    (get f 0).toNat = Status.OK ∧ HoldsU64 f.mem.read8 a.out n ∧
    (∀ p, ¬contract.writable m a p → f.mem.read8 p = m p)

private theorem apartReg {k j : Nat} (lo : 18 ≤ k) (hi : k ≤ 30) (small : j < 18) :
    BitVec.ofNat 5 k ≠ BitVec.ofNat 5 j := by
  intro heq
  have h := congrArg BitVec.toNat heq
  simp only [BitVec.toNat_ofNat] at h
  omega

private theorem bump (p : Program) (s : State) :
    p.evalInst (immOp .ADD 7 7 16) s = (put s 7 (get s 7 + 16)).advancePC := by
  simp [Program.evalInst, execInstWithSvc, evalAddSub, State.writeReg,
    State.readReg, addWithCarry64_false_res]


private theorem finish {e : Env} {m : Lantern.Reference.Memory} {a : Args}
    (he : Entry m a) (ha : admitted e m a) (b : State) (h : Ready e a 26 b)
    (n : Nat) (bound : n < 2^64) (index : get b 3 = addr n) :
    Runs e m a b n (finishLog e a) := by
  let val := addr n
  let c := (b.setMem (e.state.mem.write64 (addr a.out) val)).advancePC
  let d := (put c 0 0).advancePC
  let f := d.setPC (ret e)
  have loaded : e.prog.CodeLoaded b.mem := h.mem.symm ▸ ha.2.loaded
  have loaded' : e.prog.CodeLoaded c.mem :=
    codeAfterStore ha.1 he.outFits val ha.2.dataApart ha.2.loaded
  have pb := h.pc
  have pc : c.pc = pcAt e 27 :=
    advancePcAt (s := b.setMem (e.state.mem.write64 (addr a.out) val)) pb
  have pd : d.pc = pcAt e 28 := advancePcAt (s := put c 0 0) pc
  have out := h.out
  have store : e.prog.evalInst publish b = c := by
    have perm : b.mem.canWrite (get b 2) 8 = true := by
      rw [out,show b.mem = e.state.mem from h.mem]
      exact canWrite8_of_canWrite1 _ _ (fun _ hj => (ha.2.writePerm _
        (addr_within_sub he.outFits (by decide : 0 + 8 ≤ 8) hj)).2)
    rw [storeStep _ _ perm,out,show b.mem = e.state.mem from h.mem,
      index]
  have saved (k : Nat) (lo : 18 ≤ k) (up : k ≤ 30) : get d k = get e.state k := by
    have same : get c k = get b k := rfl
    simp only [d,getNext,getPutOther _ _ _ _ (apartReg lo up (by decide : 0 < 18)),same]
    exact h.saved k lo up
  have last : e.prog.evalInst retInst d = f := by
    rw [retStep,saved 30 (by decide) (by decide)]
    rfl
  have hit := fetch (s := d) (i := ⟨28,by decide⟩) ha.1 loaded' pd
  change _ = some retInst at hit
  have done := DWalk.last (s := d) (prog := e.prog) (mkEv := e.mkEvent) h.running
    hit (by rfl) (by rw [last]; exact h.running)
  have obs : e.mkEvent retInst d = quiet e 28 := by
    rw [ha.1.mkEvent]
    exact Event.mk.injEq .. |>.mpr ⟨pd,h.sp,rfl,rfl⟩
  rw [last,obs] at done

  have second : Fragment e b c ⟨pcAt e 26,e.state.sp,[⟨true,addr a.out,8⟩],none⟩ := by
    apply one (s := b) (i := ⟨26,by decide⟩) ha.1 loaded h.running pb rfl rfl store
    exact Event.mk.injEq .. |>.mpr ⟨pb,h.sp,congrArg (fun p => [DataAccess.mk true p 8])
        ((BitVec.add_zero (get b 2)).trans out),rfl⟩
  have third : Fragment e c d (quiet e 27) :=
    one (s := c) (i := ⟨27,by decide⟩) ha.1 loaded' h.running pc rfl rfl
      (movZStep e.prog c 0 0) (Event.mk.injEq .. |>.mpr ⟨pc,h.sp,rfl,rfl⟩)
  refine ⟨f,second _ _ (third _ _ done),⟨⟨rfl,h.sp,?_,?_⟩,h.fp⟩,?_,?_,?_⟩
  · intro j lo up
    exact saved j (by omega) (by omega)
  · exact saved 18 (by decide) (by decide)
  · simp only [f,d,getPc,getNext,getPutSame _ 0 _ (by decide)]
    rfl
  · have value : val.toNat = n := Nat.mod_eq_of_lt bound
    rw [← value]
    exact ⟨val.isLt,readLE_write64 e.state.mem a.out val he.outFits⟩
  · intro q hq
    change (e.state.mem.write64 (addr a.out) val).read8 q = _
    rw [read8_write64_outside _ _ he.outFits _ _ hq,ha.2.memory]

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
    (dst base off p : Nat) (small : dst < 18 ∧ dst ≠ 1 ∧ dst ≠ 2)
    (hi : i < 29) (op : (instrs a.fork)[i]! = field dst base (addr off))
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
    · simp only [b,getNext,getPutOther _ _ _ _ (show 1#5 ≠ BitVec.ofNat 5 dst by
        intro eq;have h := congrArg BitVec.toNat eq;simp only [BitVec.toNat_ofNat] at h;omega),h.right]
    · simp only [b,getNext,getPutOther _ _ _ _ (show 2#5 ≠ BitVec.ofNat 5 dst by
        intro eq;have h := congrArg BitVec.toNat eq;simp only [BitVec.toNat_ofNat] at h;omega),h.out]
    · intro j lo up
      simp only [b,getNext,getPutOther _ _ _ _ (apartReg lo up (show dst < 18 by omega)),h.saved j lo up]

private theorem logicalStep {e : Env} {m : Lantern.Reference.Memory} {a : Args}
    (ha : admitted e m a) {s : State} {i : Nat} (h : Ready e a i s)
    (dst : Nat) (v : BitVec 64) (small : dst < 18 ∧ dst ≠ 1 ∧ dst ≠ 2)
    (hi : i < 29) (op : Instr) (hw : (instrs a.fork)[i]! = op)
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
    · simp only [b,getNext,getPutOther _ _ _ _ (show 1#5 ≠ BitVec.ofNat 5 dst by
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

private theorem subtractStep (p : Program) (s : State) :
    p.evalInst (immOp .SUB 6 6 1) s = (put s 6 (get s 6 - 1#64)).advancePC := by
  change (put s 6 (AddWithCarry64 (get s 6) (~~~1#64) true).1).advancePC = _
  rw [subResult]


def walkLogEnd (e : Env) (a : Args) := quiet e 20 :: finishLog e a

def walkLogBody (e : Env) (m : Lantern.Reference.Memory) (a : Args)
    (floor d _b : Nat) (tail : List Event) :=
  readLog e 10 (a.config+d) :: quiet e 11 :: quiet e 12 ::
      (if value m a d < floor then tail else quiet e 13 :: quiet e 14 :: (if epoch m a < value m a d then
    quiet e 15 :: quiet e 16 :: tail else tail))

def walkLog (e : Env) (m : Lantern.Reference.Memory) (a : Args) (floor : Nat)
    (tail : List Event) : Nat → Nat → Nat → List Event
  | _, 0, _ => quiet e 9 :: tail
  | d, n+1, b => quiet e 9 :: walkLogBody e m a floor d b (quiet e 17 :: quiet e 18 :: quiet e 19 ::
      walkLog e m a floor tail (d+16) n
      (improve (epoch m a) floor (value m a d) b))

def walkLogResume (e : Env) (m : Lantern.Reference.Memory) (a : Args) (b : Nat) :=
  quiet e 20 :: (if a.fork.number = 0 then finishLog e a else quiet e 21 :: quiet e 22 :: quiet e 23 ::
      quiet e 24 :: quiet e 25 :: walkLog e m a 0 (walkLogEnd e a) 16 a.fork.number b)

def footprint (e : Env) (m : Lantern.Reference.Memory) (a : Args) :=
  readLog e 0 (a.epoch) :: quiet e 1 :: quiet e 2 ::
      readLog e 3 (a.config+96) :: readLog e 4 (a.config+400) :: quiet e 5 ::
      quiet e 6 :: quiet e 7 :: quiet e 8 ::
      walkLog e m a (fulu m a)
    (walkLogResume e m a (scan m a (fulu m a) 408 (count m a) future)) 408 (count m a) future


private theorem cbZero (p : Program) (s : State) (d : Nat) (off : BitVec 64) :
    p.evalInst (.cbz .W64 false (r d) off) s =
      if get s d == 0#64 then s.setPC (s.pc+off) else s.advancePC := by rfl


private theorem copyCountStep (p : Program) (s : State) :
    p.evalInst copyCount s = (put s 6 (get s 4)).advancePC := by
  simp [Program.evalInst,copyCount,execInstWithSvc,shiftVal,shift64,evalLogical,show s.readReg64 .xzr = 0#64 from rfl,State.readReg,State.writeReg]
  <;> rfl

private theorem capStep (p : Program) (s : State) :
    p.evalInst cap s = (put s 6 (if ConditionHolds .LS s.pstate then get s 6 else get s 8)).advancePC := by rfl

private theorem pickStep (p : Program) (s : State) :
    p.evalInst pick s = (put s 3 (if ConditionHolds .CC s.pstate then get s 8 else get s 3)).advancePC := by rfl

private theorem startBlob (p : Program) (s : State) :
    p.evalInst (immOp .ADD 7 1 408) s = (put s 7 (get s 1 + addr 408)).advancePC := by
  simp [Program.evalInst,execInstWithSvc,evalAddSub,State.writeReg,State.readReg,addWithCarry64_false_res]
  <;> rfl

private theorem startFork (p : Program) (s : State) :
    p.evalInst (immOp .ADD 7 1 16) s = (put s 7 (get s 1 + addr 16)).advancePC := by
  simp [Program.evalInst,execInstWithSvc,evalAddSub,State.writeReg,State.readReg,addWithCarry64_false_res]
  <;> rfl


private def Chain (e : Env) (m : Lantern.Reference.Memory) (a : Args) (floor second : Nat)
    (tail : List Event) (d n b : Nat) :=
  ∀ s, Ready e a 9 s →
    get s 0 = addr (epoch m a) → get s 3 = addr b → get s 4 = addr second →
    get s 5 = addr floor → get s 6 = addr n → get s 7 = addr (a.config+d) →
    Runs e m a s (ref m a) (walkLog e m a floor tail d n b)

private theorem advance {e : Env} {m : Lantern.Reference.Memory} {a : Args}
    (_he : Entry m a) (ha : admitted e m a) (floor second d n b : Nat) (tail : List Event)
    (next : Chain e m a floor second tail (d+16) n b)
    (s17 : State) (H17 : Ready e a 17 s17)
    (ep : get s17 0 = addr (epoch m a)) (best : get s17 3 = addr b)
    (mode : get s17 4 = addr second) (low : get s17 5 = addr floor)
    (left : get s17 6 = addr (n+1)) (ptr : get s17 7 = addr (a.config+d)) :
    Runs e m a s17 (ref m a) (quiet e 17 :: quiet e 18 :: quiet e 19 ::
      walkLog e m a floor tail (d+16) n b) := by
  have bumpEq : get s17 7 + 16 = addr (a.config+(d+16)) := by
    rw [ptr,← Nat.add_assoc]
    exact (BitVec.ofNat_add ..).symm
  let s18 := (put s17 7 (addr (a.config+(d+16)))).advancePC
  have eval17 : e.prog.evalInst (immOp .ADD 7 7 16) s17 = s18 := by
    rw [bump]
    simp (config := {decide := true}) only [getPc, getPS, getNext, getPutSame, getPutOther, s18, bumpEq]
    <;> rfl
  obtain ⟨step17,H18⟩ := logicalStep ha (s := s17) H17 7 (addr (a.config+(d+16)))
    (by decide) (by decide) (immOp .ADD 7 7 16) rfl eval17 (Event.mk.injEq .. |>.mpr ⟨H17.pc,H17.sp,rfl,rfl⟩) rfl rfl
  let s19 := (put s18 6 (addr n)).advancePC
  have eval18 : e.prog.evalInst (immOp .SUB 6 6 1) s18 = s19 := by
    rw [subtractStep]
    simp (config := {decide := true}) only [s18, getPc, getPS, getNext, getPutSame, getPutOther, s19, left, BitVec.ofNat_add]
    <;> rw [show addr n + addr 1 - 1#64 = addr n by change addr n + 1#64 - 1#64 = addr n;bv_omega]
    <;> rfl
  obtain ⟨step18,H19⟩ := logicalStep ha (s := s18) H18 6 (addr n)
    (by decide) (by decide) (immOp .SUB 6 6 1) rfl eval18 (Event.mk.injEq .. |>.mpr ⟨H18.pc,H18.sp,rfl,rfl⟩) rfl rfl
  let s9 := s19.setPC (s19.pc + (-40))
  have step19 : Fragment e s19 s9 (quiet e 19) :=
    one (s := s19) (i := ⟨19,by decide⟩) ha.1 (H19.mem.symm ▸ ha.2.loaded) H19.running H19.pc
      rfl rfl rfl (Event.mk.injEq .. |>.mpr ⟨H19.pc,H19.sp,rfl,rfl⟩)
  have H9 : Ready e a 9 s9 := H19.jump (-40) (by decide)
  obtain ⟨f,walk,post⟩ := next _ H9
      (by simp (config := {decide := true}) only [s19, s18, getPc, getPS, getNext, getPutSame, getPutOther, s9, ep] <;> rfl)
      (by simp (config := {decide := true}) only [s19, s18, getPc, getPS, getNext, getPutSame, getPutOther, s9, best] <;> rfl)
      (by simp (config := {decide := true}) only [s19, s18, getPc, getPS, getNext, getPutSame, getPutOther, s9, mode] <;> rfl)
      (by simp (config := {decide := true}) only [s19, s18, getPc, getPS, getNext, getPutSame, getPutOther, s9, low] <;> rfl)
      (by simp (config := {decide := true}) only [s19, s18, getPc, getPS, getNext, getPutSame, getPutOther, s9, left] <;> rfl)
      (by simp (config := {decide := true}) only [s19, s18, getPc, getPS, getNext, getPutSame, getPutOther, s9, ptr] <;> rfl)
  exact ⟨f,step17 _ _ (step18 _ _ (step19 _ _ (walk))),post⟩

private theorem inspect {e : Env} {m : Lantern.Reference.Memory} {a : Args}
    (he : Entry m a) (ha : admitted e m a) (floor second d n b : Nat) (tail : List Event)
    (fit : d+16*(n+1) ≤ 1928) (fl : floor < 2^64) (bound : b < 2^64)
    (next : Chain e m a floor second tail (d+16) n (improve (epoch m a) floor (value m a d) b))
    (s10 : State) (H10 : Ready e a 10 s10)
    (ep : get s10 0 = addr (epoch m a)) (best : get s10 3 = addr b)
    (mode : get s10 4 = addr second) (low : get s10 5 = addr floor)
    (left : get s10 6 = addr (n+1)) (ptr : get s10 7 = addr (a.config+d)) :
    Runs e m a s10 (ref m a) (walkLogBody e m a floor d b (quiet e 17 :: quiet e 18 :: quiet e 19 ::
      walkLog e m a floor tail (d+16) n (improve (epoch m a) floor (value m a d) b))) := by
  have fnat : (addr floor).toNat = floor := Nat.mod_eq_of_lt fl
  have bn : (addr b).toNat = b := Nat.mod_eq_of_lt bound
  have vn : (addr (value m a d)).toNat = value m a d := NodeWindow.word ..
  have en : (addr (epoch m a)).toNat = epoch m a := NodeWindow.word ..
  unfold walkLogBody
  unfold improve at next ⊢
  let s11 := (put s10 8 (addr (u64At m (a.config+d)))).advancePC
  obtain ⟨step10,H11⟩ := readStep ha (s := s10) H10 8 7 0 (a.config+d)
    (by decide) (by decide) rfl (by rw [ptr,BitVec.add_zero] <;> rfl) (fun _ hj => Or.inr (addr_within_sub he.configFit (by omega : d+8 ≤ 1928) hj))
  let s12 := (s11.setPState (AddWithCarry64 (addr (value m a d)) (~~~(addr floor)) true).2).advancePC
  have cmp11 : e.prog.evalInst (regOp .SUBS .xzr (r 8) (r 5)) s11 = s12 := by
    rw [cmpStep]
    simp (config := {decide := true}) only [s11, getPc, getPS, getNext, getPutSame, getPutOther, s12, low, value]
    <;> rfl
  have step11 : Fragment e s11 s12 (quiet e 11) :=
    one (s := s11) (i := ⟨11,by decide⟩) ha.1 (H11.mem.symm ▸ ha.2.loaded) H11.running H11.pc
      rfl rfl cmp11 (Event.mk.injEq .. |>.mpr ⟨H11.pc,H11.sp,rfl,rfl⟩)
  have H12 : Ready e a 12 s12 :=
    H11.flags _
  have step12 : Fragment e s12 (e.prog.evalInst (.bCond .CC 20) s12) (quiet e 12) :=
    one (s := s12) (i := ⟨12,by decide⟩) ha.1 (H12.mem.symm ▸ ha.2.loaded) H12.running H12.pc
      rfl rfl rfl (Event.mk.injEq .. |>.mpr ⟨H12.pc,H12.sp,rfl,rfl⟩)
  have br12 : e.prog.evalInst (.bCond .CC 20) s12 =
      if value m a d < floor then s12.setPC (s12.pc+20) else s12.advancePC := by
    change (if ConditionHolds .CC (AddWithCarry64 (addr (value m a d)) (~~~(addr floor)) true).2 then
      s12.setPC (s12.pc+20) else s12.advancePC) = _
    simp only [condCC,decide_eq_true_eq,BitVec.lt_def,vn,fnat,en,Nat.not_lt]
  rw [br12] at step12
  by_cases c12 : value m a d < floor
  case pos =>
    rw [ite_eq_left c12] at step12
    simp only [ite_eq_left c12] at next ⊢
    let s17 := s12.setPC (s12.pc+20)
    have H17 : Ready e a 17 s17 := H12.jump 20 (by decide)
    obtain ⟨f,walk,post⟩ := advance he ha floor second d n _ tail next _ H17
        (by simp (config := {decide := true}) only [s12, s11, getPc, getPS, getNext, getPutSame, getPutOther, s17, ep] <;> rfl)
        (by simp (config := {decide := true}) only [s12, s11, getPc, getPS, getNext, getPutSame, getPutOther, s17, best] <;> rfl)
        (by simp (config := {decide := true}) only [s12, s11, getPc, getPS, getNext, getPutSame, getPutOther, s17, mode] <;> rfl)
        (by simp (config := {decide := true}) only [s12, s11, getPc, getPS, getNext, getPutSame, getPutOther, s17, low] <;> rfl)
        (by simp (config := {decide := true}) only [s12, s11, getPc, getPS, getNext, getPutSame, getPutOther, s17, left] <;> rfl)
        (by simp (config := {decide := true}) only [s12, s11, getPc, getPS, getNext, getPutSame, getPutOther, s17, ptr] <;> rfl)
    exact ⟨f,step10 _ _ (step11 _ _ (step12 _ _ (walk))),post⟩

  rw [ite_eq_right c12] at step12
  simp only [ite_eq_right c12] at next ⊢
  let s13 := s12.advancePC
  have H13 : Ready e a 13 s13 := H12.follow
  let s14 := (s13.setPState (AddWithCarry64 (addr (value m a d)) (~~~(addr (epoch m a))) true).2).advancePC
  have cmp13 : e.prog.evalInst (regOp .SUBS .xzr (r 8) (r 0)) s13 = s14 := by
    rw [cmpStep]
    simp (config := {decide := true}) only [s13, s12, s11, getPc, getPS, getNext, getPutSame, getPutOther, s14, ep, value]
    <;> rfl
  have step13 : Fragment e s13 s14 (quiet e 13) :=
    one (s := s13) (i := ⟨13,by decide⟩) ha.1 (H13.mem.symm ▸ ha.2.loaded) H13.running H13.pc
      rfl rfl cmp13 (Event.mk.injEq .. |>.mpr ⟨H13.pc,H13.sp,rfl,rfl⟩)
  have H14 : Ready e a 14 s14 :=
    H13.flags _
  have step14 : Fragment e s14 (e.prog.evalInst (.bCond .LS 12) s14) (quiet e 14) :=
    one (s := s14) (i := ⟨14,by decide⟩) ha.1 (H14.mem.symm ▸ ha.2.loaded) H14.running H14.pc
      rfl rfl rfl (Event.mk.injEq .. |>.mpr ⟨H14.pc,H14.sp,rfl,rfl⟩)
  have br14 : e.prog.evalInst (.bCond .LS 12) s14 =
      if ¬ epoch m a < value m a d then s14.setPC (s14.pc+12) else s14.advancePC := by
    change (if ConditionHolds .LS (AddWithCarry64 (addr (value m a d)) (~~~(addr (epoch m a))) true).2 then
      s14.setPC (s14.pc+12) else s14.advancePC) = _
    simp only [condLS,decide_eq_true_eq,BitVec.lt_def,vn,fnat,en,Nat.not_lt]
  rw [br14] at step14
  by_cases c14 : epoch m a < value m a d
  case neg =>
    rw [ite_eq_left c14] at step14
    simp only [ite_eq_right c14] at next ⊢
    let s17 := s14.setPC (s14.pc+12)
    have H17 : Ready e a 17 s17 := H14.jump 12 (by decide)
    obtain ⟨f,walk,post⟩ := advance he ha floor second d n _ tail next _ H17
        (by simp (config := {decide := true}) only [s14, s13, s12, s11, getPc, getPS, getNext, getPutSame, getPutOther, s17, ep] <;> rfl)
        (by simp (config := {decide := true}) only [s14, s13, s12, s11, getPc, getPS, getNext, getPutSame, getPutOther, s17, best] <;> rfl)
        (by simp (config := {decide := true}) only [s14, s13, s12, s11, getPc, getPS, getNext, getPutSame, getPutOther, s17, mode] <;> rfl)
        (by simp (config := {decide := true}) only [s14, s13, s12, s11, getPc, getPS, getNext, getPutSame, getPutOther, s17, low] <;> rfl)
        (by simp (config := {decide := true}) only [s14, s13, s12, s11, getPc, getPS, getNext, getPutSame, getPutOther, s17, left] <;> rfl)
        (by simp (config := {decide := true}) only [s14, s13, s12, s11, getPc, getPS, getNext, getPutSame, getPutOther, s17, ptr] <;> rfl)
    exact ⟨f,step10 _ _ (step11 _ _ (step12 _ _ (step13 _ _ (step14 _ _ (walk))))),post⟩

  rw [ite_eq_right (fun h => h c14)] at step14
  simp only [ite_eq_left c14] at next ⊢
  let s15 := s14.advancePC
  have H15 : Ready e a 15 s15 := H14.follow
  let s16 := (s15.setPState (AddWithCarry64 (addr (value m a d)) (~~~(addr b)) true).2).advancePC
  have cmp15 : e.prog.evalInst (regOp .SUBS .xzr (r 8) (r 3)) s15 = s16 := by
    rw [cmpStep]
    simp (config := {decide := true}) only [s15, s14, s13, s12, s11, getPc, getPS, getNext, getPutSame, getPutOther, s16, best, value]
    <;> rfl
  have step15 : Fragment e s15 s16 (quiet e 15) :=
    one (s := s15) (i := ⟨15,by decide⟩) ha.1 (H15.mem.symm ▸ ha.2.loaded) H15.running H15.pc
      rfl rfl cmp15 (Event.mk.injEq .. |>.mpr ⟨H15.pc,H15.sp,rfl,rfl⟩)
  have H16 : Ready e a 16 s16 :=
    H15.flags _
  have value16 : get s16 8 = addr (value m a d) := by simp (config := {decide := true}) only [s16, s15, s14, s13, s12, s11, getPc, getPS, getNext, getPutSame, getPutOther, value]
  have best16 : get s16 3 = addr b := by simp (config := {decide := true}) only [s16, s15, s14, s13, s12, s11, getPc, getPS, getNext, getPutSame, getPutOther, best]
  have sel : ConditionHolds .CC s16.pstate = decide (value m a d < b) := by
    change ConditionHolds .CC (AddWithCarry64 (addr (value m a d)) (~~~(addr b)) true).2 = _
    rw [condCC]
    apply Bool.eq_iff_iff.mpr
    simp only [decide_eq_true_eq,BitVec.lt_def,vn,bn]
  let s17 := (put s16 3 (addr (min b (value m a d)))).advancePC
  have eval16 : e.prog.evalInst (pick) s16 = s17 := by
    unfold s17
    rw [pickStep,value16,best16,sel]
    simp only [decide_eq_true_eq,← Nat.not_le,ite_not,Nat.min_def]
    split <;> rfl
  obtain ⟨step16,H17⟩ := logicalStep ha (s := s16) H16 3 (addr (min b (value m a d)))
    (by decide) (by decide) (pick) rfl eval16 (Event.mk.injEq .. |>.mpr ⟨H16.pc,H16.sp,rfl,rfl⟩) rfl rfl
  obtain ⟨f,walk,post⟩ := advance he ha floor second d n _ tail next _ H17
      (by simp (config := {decide := true}) only [s17, s16, s15, s14, s13, s12, s11, getPc, getPS, getNext, getPutSame, getPutOther, ep] <;> rfl)
      (by simp (config := {decide := true}) only [s17, s16, s15, s14, s13, s12, s11, getPc, getPS, getNext, getPutSame, getPutOther, best] <;> rfl)
      (by simp (config := {decide := true}) only [s17, s16, s15, s14, s13, s12, s11, getPc, getPS, getNext, getPutSame, getPutOther, mode] <;> rfl)
      (by simp (config := {decide := true}) only [s17, s16, s15, s14, s13, s12, s11, getPc, getPS, getNext, getPutSame, getPutOther, low] <;> rfl)
      (by simp (config := {decide := true}) only [s17, s16, s15, s14, s13, s12, s11, getPc, getPS, getNext, getPutSame, getPutOther, left] <;> rfl)
      (by simp (config := {decide := true}) only [s17, s16, s15, s14, s13, s12, s11, getPc, getPS, getNext, getPutSame, getPutOther, ptr] <;> rfl)
  exact ⟨f,step10 _ _ (step11 _ _ (step12 _ _ (step13 _ _ (step14 _ _ (step15 _ _ (step16 _ _ (walk))))))),post⟩


private def Exit (e : Env) (m : Lantern.Reference.Memory) (a : Args) (second : Nat) (tail : List Event) (b : Nat) :=
  ∀ s, Ready e a 20 s → get s 0 = addr (epoch m a) → get s 3 = addr b → get s 4 = addr second →
    Runs e m a s (ref m a) tail

private theorem loop {e : Env} {m : Lantern.Reference.Memory} {a : Args}
    (he : Entry m a) (ha : admitted e m a) (floor second d n b : Nat) (tail : List Event)
    (fit : d+16*n ≤ 1928) (fl : floor < 2^64) (bound : b < 2^64)
    (done : Exit e m a second tail (scan m a floor d n b)) : Chain e m a floor second tail d n b := by
  induction n generalizing d b with
  | zero =>
    intro s9 H9 ep best mode low left ptr
    rw [walkLog]
    have step9 : Fragment e s9 (e.prog.evalInst (.cbz .W64 false (r 6) 44) s9) (quiet e 9) :=
      one (s := s9) (i := ⟨9,by decide⟩) ha.1 (H9.mem.symm ▸ ha.2.loaded) H9.running H9.pc
        rfl rfl rfl (Event.mk.injEq .. |>.mpr ⟨H9.pc,H9.sp,rfl,rfl⟩)
    have br9 : e.prog.evalInst (.cbz .W64 false (r 6) 44) s9 =
        if True then s9.setPC (s9.pc+44) else s9.advancePC := by
      rw [cbZero]
      rw [left];rfl
    rw [br9] at step9
    rw [ite_true] at step9
    obtain ⟨f,walk,post⟩ := done _ (H9.jump 44 (by decide)) ep best mode
    exact ⟨f,step9 _ _ (walk),post⟩

  | succ n ih =>
    intro s9 H9 ep best mode low left ptr
    have small : n+1 < 2^64 := by omega
    rw [walkLog]
    rw [scan] at done
    have rest := ih (d+16) _ (by omega) (improveBound bound ..) done
    have step9 : Fragment e s9 (e.prog.evalInst (.cbz .W64 false (r 6) 44) s9) (quiet e 9) :=
      one (s := s9) (i := ⟨9,by decide⟩) ha.1 (H9.mem.symm ▸ ha.2.loaded) H9.running H9.pc
        rfl rfl rfl (Event.mk.injEq .. |>.mpr ⟨H9.pc,H9.sp,rfl,rfl⟩)
    have br9 : e.prog.evalInst (.cbz .W64 false (r 6) 44) s9 =
        if False then s9.setPC (s9.pc+44) else s9.advancePC := by
      rw [cbZero]
      have ne : addr (n+1) ≠ 0#64 := by
        rw [Ne,← BitVec.toNat_inj,show (addr (n+1)).toNat = n+1 from Nat.mod_eq_of_lt small]
        exact Nat.succ_ne_zero _
      simp [left,ne]
    rw [br9] at step9
    rw [ite_false] at step9
    obtain ⟨f,walk,post⟩ := inspect he ha floor second d n b tail fit fl bound rest
      _ H9.follow ep best mode low left ptr
    exact ⟨f,step9 _ _ (walk),post⟩

private theorem last {e : Env} {m : Lantern.Reference.Memory} {a : Args}
    (he : Entry m a) (ha : admitted e m a) : Exit e m a 0 (walkLogEnd e a) (ref m a) := by
  intro s20 H20 _ best mode
  have step20 : Fragment e s20 (e.prog.evalInst (.cbz .W64 false (r 4) 24) s20) (quiet e 20) :=
    one (s := s20) (i := ⟨20,by decide⟩) ha.1 (H20.mem.symm ▸ ha.2.loaded) H20.running H20.pc
      rfl rfl rfl (Event.mk.injEq .. |>.mpr ⟨H20.pc,H20.sp,rfl,rfl⟩)
  have br20 : e.prog.evalInst (.cbz .W64 false (r 4) 24) s20 =
      if True then s20.setPC (s20.pc+24) else s20.advancePC := by
    rw [cbZero]
    rw [mode];rfl
  rw [br20] at step20
  rw [ite_true] at step20
  obtain ⟨f,walk,post⟩ := finish he ha _ (H20.jump 24 (by decide)) _ (refBound ..) best
  exact ⟨f,step20 _ _ (walk),post⟩

private theorem resume {e : Env} {m : Lantern.Reference.Memory} {a : Args}
    (he : Entry m a) (ha : admitted e m a) (b : Nat) (bound : b < 2^64)
    (correct : scan m a 0 16 a.fork.number b = ref m a) :
    Exit e m a a.fork.number (walkLogResume e m a b) b := by
  intro s20 H20 ep best mode
  have boundFork := forkBound a.fork
  have fnat : (addr a.fork.number).toNat = a.fork.number := Nat.mod_eq_of_lt (by omega)
  unfold walkLogResume
  have step20 : Fragment e s20 (e.prog.evalInst (.cbz .W64 false (r 4) 24) s20) (quiet e 20) :=
    one (s := s20) (i := ⟨20,by decide⟩) ha.1 (H20.mem.symm ▸ ha.2.loaded) H20.running H20.pc
      rfl rfl rfl (Event.mk.injEq .. |>.mpr ⟨H20.pc,H20.sp,rfl,rfl⟩)
  have br20 : e.prog.evalInst (.cbz .W64 false (r 4) 24) s20 =
      if a.fork.number = 0 then s20.setPC (s20.pc+24) else s20.advancePC := by
    rw [cbZero]
    rw [mode]
    simp only [beq_iff_eq,← BitVec.toNat_inj,fnat] <;> rfl
  rw [br20] at step20
  by_cases z : a.fork.number = 0
  case pos =>
    rw [z,scan] at correct
    simp only [ite_eq_left z]
    rw [ite_eq_left z] at step20
    obtain ⟨f,walk,post⟩ := finish he ha _ (H20.jump 24 (by decide)) b bound best
    rw [← correct]
    exact ⟨f,step20 _ _ (walk),post⟩

  simp only [ite_eq_right z]
  have next : Chain e m a 0 0 (walkLogEnd e a) 16 a.fork.number b :=
    loop he ha 0 0 16 _ b (walkLogEnd e a) (by omega) (by decide) bound
      (by rw [correct]; exact last he ha)
  rw [ite_eq_right z] at step20
  let s21 := s20.advancePC
  have H21 : Ready e a 21 s21 := H20.follow
  let s22 := (put s21 6 (addr a.fork.number)).advancePC
  have eval21 : e.prog.evalInst (copyCount) s21 = s22 := by
    rw [copyCountStep]
    simp (config := {decide := true}) only [s21, getPc, getPS, getNext, getPutSame, getPutOther, s22, mode]
    <;> rfl
  obtain ⟨step21,H22⟩ := logicalStep ha (s := s21) H21 6 (addr a.fork.number)
    (by decide) (by decide) (copyCount) rfl eval21 (Event.mk.injEq .. |>.mpr ⟨H21.pc,H21.sp,rfl,rfl⟩) rfl rfl
  let s23 := (put s22 4 (0)).advancePC
  have eval22 : e.prog.evalInst (movZ 4 0) s22 = s23 := by
    exact movZStep _ _ 4 0
  obtain ⟨step22,H23⟩ := logicalStep ha (s := s22) H22 4 (0)
    (by decide) (by decide) (movZ 4 0) rfl eval22 (Event.mk.injEq .. |>.mpr ⟨H22.pc,H22.sp,rfl,rfl⟩) rfl rfl
  let s24 := (put s23 5 (0)).advancePC
  have eval23 : e.prog.evalInst (movZ 5 0) s23 = s24 := by
    exact movZStep _ _ 5 0
  obtain ⟨step23,H24⟩ := logicalStep ha (s := s23) H23 5 (0)
    (by decide) (by decide) (movZ 5 0) rfl eval23 (Event.mk.injEq .. |>.mpr ⟨H23.pc,H23.sp,rfl,rfl⟩) rfl rfl
  let s25 := (put s24 7 (addr (a.config+16))).advancePC
  have eval24 : e.prog.evalInst (immOp .ADD 7 1 16) s24 = s25 := by
    rw [startFork]
    simp (config := {decide := true}) only [s24, s23, s22, s21, getPc, getPS, getNext, getPutSame, getPutOther, s25, H20.right, ← BitVec.ofNat_add]
    <;> rfl
  obtain ⟨step24,H25⟩ := logicalStep ha (s := s24) H24 7 (addr (a.config+16))
    (by decide) (by decide) (immOp .ADD 7 1 16) rfl eval24 (Event.mk.injEq .. |>.mpr ⟨H24.pc,H24.sp,rfl,rfl⟩) rfl rfl
  let s9 := s25.setPC (s25.pc + (-64))
  have step25 : Fragment e s25 s9 (quiet e 25) :=
    one (s := s25) (i := ⟨25,by decide⟩) ha.1 (H25.mem.symm ▸ ha.2.loaded) H25.running H25.pc
      rfl rfl rfl (Event.mk.injEq .. |>.mpr ⟨H25.pc,H25.sp,rfl,rfl⟩)
  have H9 : Ready e a 9 s9 := H25.jump (-64) (by decide)
  obtain ⟨f,walk,post⟩ := next _ H9
      (by simp (config := {decide := true}) only [s25, s24, s23, s22, s21, getPc, getPS, getNext, getPutSame, getPutOther, s9, ep] <;> rfl)
      (by simp (config := {decide := true}) only [s25, s24, s23, s22, s21, getPc, getPS, getNext, getPutSame, getPutOther, s9, best] <;> rfl)
      (by simp (config := {decide := true}) only [s25, s24, s23, s22, s21, getPc, getPS, getNext, getPutSame, getPutOther, s9, mode] <;> rfl)
      (by simp (config := {decide := true}) only [s25, s24, s23, s22, s21, getPc, getPS, getNext, getPutSame, getPutOther, s9] <;> rfl)
      (by simp (config := {decide := true}) only [s25, s24, s23, s22, s21, getPc, getPS, getNext, getPutSame, getPutOther, s9] <;> rfl)
      (by simp (config := {decide := true}) only [s25, s24, s23, s22, s21, getPc, getPS, getNext, getPutSame, getPutOther, s9] <;> rfl)
  exact ⟨f,step20 _ _ (step21 _ _ (step22 _ _ (step23 _ _ (step24 _ _ (step25 _ _ (walk)))))),post⟩

theorem execution (e : Env) (m : Lantern.Reference.Memory) (a : Args)
    (he : Entry m a) (ha : admitted e m a) :
    Runs e m a e.state (ref m a) (footprint e m a) := by
  let s0 := e.state
  have H0 : Ready e a 0 s0 :=
    ⟨by simpa [s0,pcAt,ha.1.offset] using ha.2.pc,ha.2.running,rfl,rfl,rfl,
      ha.2.argRegs 1 (by simp [argsList,ComputeForkVersion.argsList]),ha.2.argRegs 2 (by simp [argsList,ComputeForkVersion.argsList]),fun _ _ _ => rfl⟩
  have base : get s0 0 = addr a.epoch := ha.2.argRegs 0 (by simp [argsList,ComputeForkVersion.argsList])
  let v := scan m a (fulu m a) 408 (count m a) future
  have cv : scan m a 0 16 a.fork.number v = ref m a := (ref_eq m a).symm
  have vb : v < 2^64 := scanBound _ _ _ _ _ _ (by decide)
  have fit := countBound m a
  have start : Chain e m a (fulu m a) a.fork.number (walkLogResume e m a v) 408 (count m a) future :=
    loop he ha _ _ _ _ _ (walkLogResume e m a v) (by omega)
      (SeenSize.u64At_lt ..) (by decide) (resume he ha v vb cv)
  have lnat : (addr (limit a.fork)).toNat = limit a.fork := by cases a.fork <;> decide
  let s1 := (put s0 0 (addr (u64At m (a.epoch)))).advancePC
  obtain ⟨step0,H1⟩ := readStep ha (s := s0) H0 0 0 0 (a.epoch)
    (by decide) (by decide) rfl (by rw [base,BitVec.add_zero]) (fun _ hj => Or.inl (addr_within_sub he.epochFit (by decide : 0+8 ≤ 8) hj))
  let s2 := (put s1 3 (addr future)).advancePC
  have eval1 : e.prog.evalInst (absent) s1 = s2 := by
    rfl
  obtain ⟨step1,H2⟩ := logicalStep ha (s := s1) H1 3 (addr future)
    (by decide) (by decide) (absent) rfl eval1 (Event.mk.injEq .. |>.mpr ⟨H1.pc,H1.sp,rfl,rfl⟩) rfl rfl
  let s3 := (put s2 4 (addr a.fork.number)).advancePC
  have eval2 : e.prog.evalInst (movZ 4 (BitVec.ofNat 16 a.fork.number)) s2 = s3 := by
    cases h : a.fork <;> simp only [h,s3] <;> rfl
  obtain ⟨step2,H3⟩ := logicalStep ha (s := s2) H2 4 (addr a.fork.number)
    (by decide) (by decide) (movZ 4 (BitVec.ofNat 16 a.fork.number)) rfl eval2 (Event.mk.injEq .. |>.mpr ⟨H2.pc,H2.sp,rfl,rfl⟩) rfl rfl
  let s4 := (put s3 5 (addr (u64At m (a.config+96)))).advancePC
  obtain ⟨step3,H4⟩ := readStep ha (s := s3) H3 5 1 96 (a.config+96)
    (by decide) (by decide) rfl (by rw [H3.right,← BitVec.ofNat_add]) (fun _ hj => Or.inr (addr_within_sub he.configFit (by decide : 96+8 ≤ 1928) hj))
  let s5 := (put s4 6 (addr (u64At m (a.config+400)))).advancePC
  obtain ⟨step4,H5⟩ := readStep ha (s := s4) H4 6 1 400 (a.config+400)
    (by decide) (by decide) rfl (by rw [H4.right,← BitVec.ofNat_add]) (fun _ hj => Or.inr (addr_within_sub he.configFit (by decide : 400+8 ≤ 1928) hj))
  let s6 := (put s5 8 (addr (limit a.fork))).advancePC
  have eval5 : e.prog.evalInst (movZ 8 (BitVec.ofNat 16 (limit a.fork))) s5 = s6 := by
    cases h : a.fork <;> simp only [h,s6] <;> rfl
  obtain ⟨step5,H6⟩ := logicalStep ha (s := s5) H5 8 (addr (limit a.fork))
    (by decide) (by decide) (movZ 8 (BitVec.ofNat 16 (limit a.fork))) rfl eval5 (Event.mk.injEq .. |>.mpr ⟨H5.pc,H5.sp,rfl,rfl⟩) rfl rfl
  let s7 := (s6.setPState (AddWithCarry64 (addr (u64At m (a.config+400))) (~~~(addr (limit a.fork))) true).2).advancePC
  have cmp6 : e.prog.evalInst (regOp .SUBS .xzr (r 6) (r 8)) s6 = s7 := by
    rw [cmpStep]
    simp (config := {decide := true}) only [s6, s5, s4, s3, s2, s1, getPc, getPS, getNext, getPutSame, getPutOther, s7]
    <;> rfl
  have step6 : Fragment e s6 s7 (quiet e 6) :=
    one (s := s6) (i := ⟨6,by decide⟩) ha.1 (H6.mem.symm ▸ ha.2.loaded) H6.running H6.pc
      rfl rfl cmp6 (Event.mk.injEq .. |>.mpr ⟨H6.pc,H6.sp,rfl,rfl⟩)
  have H7 : Ready e a 7 s7 :=
    H6.flags _
  have nreg : get s7 6 = addr (u64At m (a.config+400)) := by simp (config := {decide := true}) only [s7, s6, s5, getPc, getPS, getNext, getPutSame, getPutOther]
  have lreg : get s7 8 = addr (limit a.fork) := by simp (config := {decide := true}) only [s7, s6, getPc, getPS, getNext, getPutSame, getPutOther]
  have sel : ConditionHolds .LS s7.pstate = decide (u64At m (a.config+400) ≤ limit a.fork) := by
    change ConditionHolds .LS (AddWithCarry64 (addr (u64At m (a.config+400))) (~~~(addr (limit a.fork))) true).2 = _
    rw [condLS,NodeWindow.word,lnat]
  let s8 := (put s7 6 (addr (count m a))).advancePC
  have eval7 : e.prog.evalInst (cap) s7 = s8 := by
    unfold s8
    rw [capStep,nreg,lreg,sel]
    simp only [decide_eq_true_eq,count,Nat.min_def]
    split <;> rfl
  obtain ⟨step7,H8⟩ := logicalStep ha (s := s7) H7 6 (addr (count m a))
    (by decide) (by decide) (cap) rfl eval7 (Event.mk.injEq .. |>.mpr ⟨H7.pc,H7.sp,rfl,rfl⟩) rfl rfl
  let s9 := (put s8 7 (addr (a.config+408))).advancePC
  have eval8 : e.prog.evalInst (immOp .ADD 7 1 408) s8 = s9 := by
    rw [startBlob]
    simp (config := {decide := true}) only [s8, s7, s6, s5, s4, s3, s2, s1, getPc, getPS, getNext, getPutSame, getPutOther, s9, H0.right, ← BitVec.ofNat_add]
    <;> rfl
  obtain ⟨step8,H9⟩ := logicalStep ha (s := s8) H8 7 (addr (a.config+408))
    (by decide) (by decide) (immOp .ADD 7 1 408) rfl eval8 (Event.mk.injEq .. |>.mpr ⟨H8.pc,H8.sp,rfl,rfl⟩) rfl rfl
  obtain ⟨f,walk,post⟩ := start _ H9
      (by simp (config := {decide := true}) only [s9, s8, s7, s6, s5, s4, s3, s2, s1, getPc, getPS, getNext, getPutSame, getPutOther, epoch, fulu] <;> rfl)
      (by simp (config := {decide := true}) only [s9, s8, s7, s6, s5, s4, s3, s2, s1, getPc, getPS, getNext, getPutSame, getPutOther, epoch, fulu] <;> rfl)
      (by simp (config := {decide := true}) only [s9, s8, s7, s6, s5, s4, s3, s2, s1, getPc, getPS, getNext, getPutSame, getPutOther, epoch, fulu] <;> rfl)
      (by simp (config := {decide := true}) only [s9, s8, s7, s6, s5, s4, s3, s2, s1, getPc, getPS, getNext, getPutSame, getPutOther, epoch, fulu] <;> rfl)
      (by simp (config := {decide := true}) only [s9, s8, s7, s6, s5, s4, s3, s2, s1, getPc, getPS, getNext, getPutSame, getPutOther, epoch, fulu] <;> rfl)
      (by simp (config := {decide := true}) only [s9, s8, s7, s6, s5, s4, s3, s2, s1, getPc, getPS, getNext, getPutSame, getPutOther, epoch, fulu] <;> rfl)
  exact ⟨f,step0 _ _ (step1 _ _ (step2 _ _ (step3 _ _ (step4 _ _ (step5 _ _ (step6 _ _ (step7 _ _ (step8 _ _ (walk))))))))),post⟩

private structure Safe (e : Env) (a : Args) (l : List Event) (fuel : Nat) : Prop where
  sp : ∀ ev ∈ l, ev.low = e.state.sp
  silent : calls e l = []
  accesses : ∀ x ∈ l.flatMap Event.accesses,
    x = ⟨true, addr a.out, 8⟩ ∨ (∃ d, d+8 ≤ 8 ∧ x = ⟨false,addr (a.epoch+d),8⟩) ∨
      ∃ d, d+8 ≤ 1928 ∧ x = ⟨false,addr (a.config+d),8⟩
  steps : l.length ≤ fuel

private theorem Safe.add {e : Env} {a : Args} {l : List Event} {fuel : Nat}
    (h : Safe e a l fuel) (i : Nat) (xs : List DataAccess)
    (ok : ∀ x ∈ xs, x = ⟨true, addr a.out, 8⟩ ∨ (∃ d, d+8 ≤ 8 ∧ x = ⟨false,addr (a.epoch+d),8⟩) ∨
      ∃ d, d+8 ≤ 1928 ∧ x = ⟨false,addr (a.config+d),8⟩) :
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


private theorem Safe.cfg {e : Env} {a : Args} {l : List Event} {fuel : Nat}
    (h : Safe e a l fuel) (i d : Nat) (ok : d+8 ≤ 1928) :
    Safe e a (readLog e i (a.config+d) :: l) (fuel+1) :=
  h.add i _ (fun _ hx => Or.inr (Or.inr ⟨d,ok,List.mem_singleton.mp hx⟩))

private theorem Safe.ep {e : Env} {a : Args} {l : List Event} {fuel : Nat}
    (h : Safe e a l fuel) (i d : Nat) (ok : d+8 ≤ 8) :
    Safe e a (readLog e i (a.epoch+d) :: l) (fuel+1) :=
  h.add i _ (fun _ hx => Or.inr (Or.inl ⟨d,ok,List.mem_singleton.mp hx⟩))

private theorem safeFinish (e : Env) (a : Args) :
    Safe e a (finishLog e a) 3 := by
  have nil : Safe e a [] 0 := ⟨by simp,rfl,by simp,by simp⟩
  have tail := (nil.skip 28).skip 27
  exact tail.add 26 [⟨true,addr a.out,8⟩] (by simp)


private theorem Safe.raise {e : Env} {a : Args} {l : List Event} {u v : Nat}
    (h : Safe e a l u) (le : u ≤ v) : Safe e a l v :=
  ⟨h.sp,h.silent,h.accesses,Nat.le_trans h.steps le⟩

private theorem safe (e : Env) (m : Lantern.Reference.Memory) (a : Args) (floor d n b fuel : Nat)
    (tail : List Event) (h : Safe e a tail fuel) (fit : d+16*n ≤ 1928) :
    Safe e a (walkLog e m a floor tail d n b) (11*n+1+fuel) := by
  induction n generalizing d b with
  | zero => rw [walkLog]; exact (h.skip 9).raise (by omega)
  | succ n ih =>
    rw [walkLog,walkLogBody]
    have rest := ih (d+16) (improve (epoch m a) floor (value m a d) b) (by omega)
    split
    · exact (((((((rest.skip 19).skip 18).skip 17).skip 12).skip 11).cfg 10 d (by omega)).skip 9).raise (by omega)
    split
    · exact (((((((((((rest.skip 19).skip 18).skip 17).skip 16).skip 15).skip 14).skip 13).skip 12).skip 11).cfg 10 d (by omega)).skip 9).raise (by omega)
    · exact (((((((((rest.skip 19).skip 18).skip 17).skip 14).skip 13).skip 12).skip 11).cfg 10 d (by omega)).skip 9).raise (by omega)

private theorem safety (e : Env) (m : Lantern.Reference.Memory) (a : Args) (_he : Entry m a) :
    Safe e a (footprint e m a) (stepBound m a) := by
  have ok := safeFinish e a
  have f := forkBound a.fork
  have hc := countBound m a
  let v := scan m a (fulu m a) 408 (count m a) future
  have later : Safe e a (walkLogResume e m a v) (11*a.fork.number+11) := by
    unfold walkLogResume
    split
    · exact (ok.skip 20).raise (by omega)
    · have after := safe e m a 0 16 a.fork.number v 4 (walkLogEnd e a) (ok.skip 20) (by omega)
      exact ((((((after.skip 25).skip 24).skip 23).skip 22).skip 21).skip 20).raise (by omega)
  have prefixRun := safe e m a (fulu m a) 408 (count m a) future _ _ later (by omega)
  unfold footprint stepBound
  exact (((((((((prefixRun.skip 8).skip 7).skip 6).skip 5).cfg 4 400 (by omega)).cfg 3 96 (by omega)).skip 2).skip 1).ep 0 0 (by decide)).raise (by omega)

private theorem access {e : Env} {m : Lantern.Reference.Memory} {a : Args} (he : Entry m a)
    {l : List Event} (hs : Safe e a l (stepBound m a))
    (w : Bool) (q : Lantern.Reference.Address) (h : q ∈ dataBytes e w l) :
    if w then contract.writable m a q else contract.readable m a q := by
  obtain ⟨x,hx,hq⟩ := List.mem_flatMap.mp (List.mem_filter.mp h).1
  obtain ⟨hx,hw⟩ := List.mem_filter.mp hx
  rw [← beq_iff_eq.mp hw]
  obtain ⟨j,hj,rfl⟩ := List.mem_map.mp hq
  rcases hs.accesses _ hx with rfl | ⟨d,hd,rfl⟩ | ⟨d,hd,rfl⟩
  · exact addr_within_sub he.outFits (by decide : 0 + 8 ≤ 8) (List.mem_range.mp hj)
  · exact Or.inl (addr_within_sub he.epochFit hd (List.mem_range.mp hj))
  · exact Or.inr (addr_within_sub he.configFit hd (List.mem_range.mp hj))

theorem equal : spec.Equal .arm64 stepBound machine := by
  intro e m a he ha
  have hs := safety e m a he
  have runOK := execution e m a he ha
  generalize footprint e m a = l at hs runOK
  obtain ⟨t,walk,retOk,status,out,frame⟩ := runOK
  refine ⟨⟨t, project e t l, l, walk, rfl⟩, ?_⟩
  intro f run ex
  obtain ⟨trace, hw, rfl⟩ := ex
  obtain ⟨rfl,rfl⟩ := DWalk.unique hw walk
  refine ⟨⟨⟨status,out⟩, fun q hq => Or.inl (access (e := e) he hs true q hq),
    fun q hq => Or.inl (access (e := e) he hs false q hq), fun q hq _ _ => frame q hq,
    fun _ _ h => h.elim, fun _ => rfl, ?_, ?_, hs.steps, rfl⟩, retOk⟩
  · intro c hc
    change c ∈ calls e trace at hc
    rw [hs.silent] at hc
    exact (List.not_mem_nil hc).elim
  · exact Nat.le_of_eq (stackUse_eq_zero_of_sp e _ hs.sp)


private theorem sameLog {e₁ e₂ : Env} {m₁ m₂ : Lantern.Reference.Memory} {a : Args}
    (he : Entry m₁ a) (hp : SamePublic e₁ e₂)
    (hm : ∀ p, contract.readable m₁ a p → ¬contract.secret m₁ a p → m₁ p = m₂ p) :
    footprint e₁ m₁ a = footprint e₂ m₂ a := by

  have hepoch (d : Nat) (hd : d+8 ≤ 8) :
      u64At m₁ (a.epoch+d) = u64At m₂ (a.epoch+d) := by
    apply GetMaxPayloadGasLimit.u64At_congr
    intro j hj
    apply hm _ _ (fun h => h)
    rw [show addr (a.epoch+d+j) = addr (a.epoch+d) + addr j from BitVec.ofNat_add ..]
    exact Or.inl (addr_within_sub he.epochFit hd hj)
  have hc (d : Nat) (hd : d+8 ≤ 1928) :
      u64At m₁ (a.config+d) = u64At m₂ (a.config+d) := by
    apply GetMaxPayloadGasLimit.u64At_congr
    intro j hj
    apply hm _ _ (fun h => h)
    rw [show addr (a.config+d+j) = addr (a.config+d) + addr j from BitVec.ofNat_add ..]
    exact Or.inr (addr_within_sub he.configFit hd hj)
  have epEq : epoch m₁ a = epoch m₂ a := hepoch 0 (by decide)
  have fuluEq : fulu m₁ a = fulu m₂ a := hc 96 (by decide)
  have rawEq := hc 400 (by decide)
  have countEq : count m₁ a = count m₂ a := by unfold count;rw [rawEq]
  have valEq (d : Nat) (h : d+8 ≤ 1928) : value m₁ a d = value m₂ a d := hc d h
  have sc (floor d n b : Nat) (fit : d+16*n ≤ 1928) :
      scan m₁ a floor d n b = scan m₂ a floor d n b := by
    induction n generalizing d b with
    | zero => rfl
    | succ n ih =>
      rw [scan,scan,epEq,valEq d (by omega),ih _ _ (by omega)]
  have f := forkBound a.fork
  have cap := countBound m₂ a
  have aux (floor d n b : Nat) (l : List Event) (fit : d+16*n ≤ 1928) :
      walkLog e₁ m₁ a floor l d n b = walkLog e₂ m₂ a floor l d n b := by
    induction n generalizing d b with
    | zero => simp only [walkLog,readLog,quiet,finishLog,pcAt,hp.1,hp.2.2.2.2.2.1]
    | succ n ih =>
      have agree (b : Nat) := ih (d+16) b (by omega)
      rw [walkLog,walkLog]
      simp only [walkLogBody,epEq,valEq d (by omega),agree,readLog,quiet,finishLog,pcAt,hp.1,hp.2.2.2.2.2.1]
  have later (b : Nat) : walkLogResume e₁ m₁ a b = walkLogResume e₂ m₂ a b := by
    have second (l : List Event) := aux 0 16 a.fork.number b l (by omega)
    simp only [walkLogResume,second,walkLogEnd,readLog,quiet,finishLog,pcAt,hp.1,hp.2.2.2.2.2.1]
  have first (l : List Event) := aux (fulu m₂ a) 408 (count m₂ a) future l (by omega)
  have eqScan := sc (fulu m₂ a) 408 (count m₂ a) future (by omega)
  simp only [footprint,fuluEq,countEq,rawEq,eqScan,later,first,readLog,quiet,finishLog,pcAt,hp.1,hp.2.2.2.2.2.1]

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

abbrev ControlTrace := Lantern.Reference.NextForkEpoch.ControlTrace machine controlExecution

theorem controlTrace : ControlTrace := by
  intro e₁ e₂ m₁ m₂ a f₁ f₂ pcs₁ pcs₂ he₁ he₂ ha₁ ha₂ hp hm ex₁ ex₂
  obtain ⟨_, hw₁, _⟩ := execution e₁ m₁ a he₁ ha₁
  obtain ⟨_, hw₂, _⟩ := execution e₂ m₂ a he₂ ha₂
  obtain ⟨t₁, hx₁, rfl⟩ := ex₁
  obtain ⟨t₂, hx₂, rfl⟩ := ex₂
  rw [(DWalk.unique hx₁ hw₁).2, (DWalk.unique hx₂ hw₂).2]
  exact congrArg (List.map Event.pc) (sameLog he₁ hp hm)

private def sampleArgs : Args := ⟨.mainnet, .gloas, 0x2000038, 0x2010000, 0x2100000⟩
private def sampleBase : Lantern.Reference.Address := 0x37b040
private def sampleProg : Program := .ofWords sampleBase (words .gloas).toList
private def sampleData (_q : Lantern.Reference.Address) : BitVec 8 :=
  0
private def sampleMem : Arm64.Memory := {
  cells := fun p => if sampleBase.toNat ≤ p.toNat ∧ p.toNat < sampleBase.toNat + 116 then
    some (some Perm.rx, (sampleProg).code[(p - sampleBase).toNat]!)
    else some (some Perm.rw, sampleData p)
}
private def sampleEnv : Env := {
  state := {
    pc := sampleBase
    sp := 0x3000000
    regs := ((RegFile.empty.write 0 (addr sampleArgs.epoch)).write 1 (addr sampleArgs.config)).write 2 (addr sampleArgs.out)
    mem := (sampleMem)
    status := .Running
  }
  prog := (sampleProg)
  base := sampleBase
  textBytes := 116
  calleeName := fun _ => ""
  mkEvent := event
  stackBytes := 0
  entryOffset := 0
}

private theorem sampleLoaded : (sampleProg).CodeLoaded (sampleMem) := by
  unfold Program.CodeLoaded
  refine ⟨by decide, by decide, ?_⟩
  intro i hi
  change i < 116 at hi
  have hp : (sampleBase + addr i).toNat = 0x37b040 + i := by
    rw [BitVec.toNat_add, BitVec.toNat_ofNat, show sampleBase.toNat = 0x37b040 from rfl,
      Nat.mod_eq_of_lt (by omega : i < 2 ^ 64), Nat.mod_eq_of_lt (by omega)]
  have hi' : (sampleBase + addr i - sampleBase).toNat = i := by
    rw [show sampleBase + addr i - sampleBase = addr i by bv_omega]
    rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]
  have hc : (sampleMem).cells (sampleBase + addr i) = some (some Perm.rx, (sampleProg).code[i]) := by
    simp only [sampleMem, hp, show sampleBase.toNat = 0x37b040 from rfl, hi']
    rw [ite_eq_left (by omega : 0x37b040 ≤ 0x37b040 + i ∧ 0x37b040 + i < 0x37b040 + 116),
      getElem!_pos (sampleProg).code i hi]
  change (sampleMem).read8 (sampleBase + addr i) = _ ∧ (sampleMem).perm (sampleBase + addr i) = some Perm.rx ∧
    (sampleMem).isLazyFree (sampleBase + addr i) = false
  simp [Arm64.Memory.read8, Arm64.Memory.perm, Arm64.Memory.isLazyFree, hc] <;> exact ⟨rfl, rfl⟩

private theorem samplePerm (q : Lantern.Reference.Address) (hq : 0x37b040 + 116 ≤ q.toNat) :
    (sampleMem).canRead q 1 = true ∧ (sampleMem).canWrite q 1 = true := by
  have hc : (sampleMem).cells q = some (some Perm.rw, sampleData q) := by
    change (if 0x37b040 ≤ q.toNat ∧ q.toNat < 0x37b040 + 116 then _ else _) = _
    rw [ite_eq_right (by omega : ¬(0x37b040 ≤ q.toNat ∧ q.toNat < 0x37b040 + 116))]
  simp only [Arm64.Memory.canRead, Arm64.Memory.canWrite, Arm64.Memory.allPerm, Arm64.Memory.allNoLazyFree,
    Arm64.Memory.perm, Arm64.Memory.isLazyFree, hc]
  exact ⟨rfl, rfl⟩

theorem nonVacuity : ∃ e m a, contract.entry m a ∧ (machine).admissible e m a := by
  refine ⟨(sampleEnv), (sampleMem).read8, sampleArgs, ?_, ?_⟩
  · change Entry (sampleMem).read8 sampleArgs
    constructor
    all_goals first | (unfold Fits; decide) | (unfold Apart; decide) | (decide +kernel)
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
      change 0x37b040 ≤ q.toNat ∧ q.toNat < 0x37b040 + 116 at h
      omega
    · intro q hq
      change 0x3000000 - 0 ≤ q.toNat ∧ q.toNat < 0x3000000 at hq
      omega
    · intro q hq
      change (0x2000038 ≤ q.toNat ∧ q.toNat < 0x2000038 + 8) ∨
        (0x2010000 ≤ q.toNat ∧ q.toNat < 0x2010000 + 1928) at hq
      exact ((samplePerm) q (by omega)).1
    · intro q hq
      change 0x2100000 ≤ q.toNat ∧ q.toNat < 0x2100000 + 8 at hq
      exact (samplePerm) q (by omega)


end Lantern.ARM64.NextForkEpoch
