import LanternReference.GetMaxPayloadGasLimit
import LanternReference.DbFind
import LanternModels.ARM64.lantern_db_findImage
import LanternProofs.ARM64.lantern_app_store_slot.Loop

namespace Lantern.ARM64.DbFind

open Arm64 Lantern.Contract Lantern.Models Lantern.Models.ARM64
open Lantern.Reference Lantern.Reference.DbFind
open Lantern.Proofs.ARM64.Contract Lantern.Proofs.ARM64.Helpers Lantern.Proofs.ARM64.Helpers.Mem
open Lantern.Proofs.ARM64.lantern_app_store_slot
  (r get put load movZ regOp retInst event loadStep movZStep immOp subResult cmpStep subC subZ addRegStep subRegStep retStep
    getPutSame getPutOther getNext getPc pcAt advancePcAt pcForward)

set_option linter.unusedSimpArgs false
set_option maxHeartbeats 2400000
set_option maxRecDepth 6144

private abbrev contract := spec


abbrev stepBound (_ : Lantern.Reference.Memory) (a : Args) : Nat := 26*a.count+12

abbrev words := lantern_db_find.words0


private abbrev field (dst base : Nat) (off : BitVec 64) : Instr :=
  .ldr .W64 .X64 false (r dst) (.Offset (r base) off)
private abbrev absent : Instr := .moveWide .W64 .MOVN (r 17) 0 0
private def publish : Instr := .str .X64 (r 17) (.Offset (r 2) 0)

private abbrev rowAddr : Instr := .dataProc3 .W64 .MADD (r 13) (r 17) (r 13) (r 16)
private abbrev masked : Instr := .logicalShift .W64 .AND (r 10) (r 10) (r 9) .LSL 0
private abbrev indexed : Instr := .ldr .W64 .X64 false (r 17) (.RegOffset (r 12) (r 10) .UXTX 3)

def instrs : Array Instr :=
  #[field 12 0 40, regOp .ADD (r 12) (r 0) (r 12), field 11 0 48,
    immOp .SUB 9 11 1, field 16 0 24, regOp .ADD (r 16) (r 0) (r 16),
    field 10 1 0, masked, indexed,
    .cbz .W64 false (r 17) 100, immOp .SUB 17 17 1, movZ 13 104,
    rowAddr, field 14 13 0, field 15 1 0,
    regOp .SUBS .xzr (r 14) (r 15), .bCond .NE 52, field 14 13 8,
    field 15 1 8, regOp .SUBS .xzr (r 14) (r 15), .bCond .NE 36,
    field 14 13 16, field 15 1 16, regOp .SUBS .xzr (r 14) (r 15),
    .bCond .NE 20, field 14 13 24, field 15 1 24,
    regOp .SUBS .xzr (r 14) (r 15), .bCond .EQ 28, immOp .SUB 11 11 1,
    .cbz .W64 false (r 11) 16, immOp .ADD 10 10 1, masked,
    .b (-100), absent, publish,
    movZ 0 0, retInst]

theorem decoded (i : Fin 38) : decode (words)[i.val]! = some (instrs)[i.val]! := by decide +revert

def program (e : Env) : Program := .ofWords e.base (words).toList

structure Image (e : Env) : Prop where
  offset : e.entryOffset = 0
  size : e.textBytes = 152
  prog : e.prog = program e
  mkEvent : e.mkEvent = event

def admitted (e : Env) (m : Lantern.Reference.Memory) (a : Args) : Prop :=
  Image e ∧ Admissible (argsList a) 0 (contract.readable m a) (contract.writable m a) e m

def floatingState (s : State) := (s.vregs, s.fpsr)

def machine : Lantern.Contract.Machine Args where
  Env := Env
  Final := State
  admissible := admitted
  stack := stack
  exec := Exec
  returned e f := Returned e f ∧ floatingState f = floatingState e.state
  samePublic := SamePublic

private theorem fetch {e : Env} (h : Image e) {s : State}
    (placed : e.prog.CodeLoaded s.mem) {i : Fin 38} (pc : s.pc = pcAt e i.val) :
    e.prog.fetchMem s.mem s.pc = some (instrs)[i.val]! := by
  rw [h.prog] at placed ⊢
  rw [pc, pcAt, program, fetch_word_at _ _ _ placed ⟨i.val, i.isLt⟩]
  have ix : i.val < (words).size := i.isLt
  simpa only [getElem!_pos (words) i.val ix] using decoded i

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
    p.evalInst publish s = (s.setMem (s.mem.write64 (get s 2) (get s 17))).advancePC := by
  change s.mem.canWrite (s.readReg64 (.gpr 2#5)) 8 = true at hc
  simp [Program.evalInst, publish, execInstWithSvc, execStr, checkAddrSPAligned, checkRegSPAligned,
    evalAddrMode, AddrMode.baseReg, MemWidth.bytes, Memory.writeSized, argReg, hc]
  rfl

private theorem codeAfterStore {e : Env} (h : Image e) {mem : Arm64.Memory} {out : Nat}
    (hf : Fits out 8) (v : BitVec 64) (apart : ∀ p, Within out 8 p → ¬image e p)
    (hc : e.prog.CodeLoaded mem) : e.prog.CodeLoaded (mem.write64 (addr out) v) := by
  rw [Program.CodeLoaded] at hc ⊢
  obtain ⟨hal, hfit, hcells⟩ := hc
  refine ⟨hal, hfit, fun i hi => ?_⟩
  obtain ⟨hread, hp, hl⟩ := hcells i hi
  have hsize : e.prog.code.length = 152 := by
    rw [h.prog, program, ofWords_code_length]
    decide
  have hbase : e.prog.base = e.base := by rw [h.prog, program]; rfl
  have hout : ¬Within out 8 (e.prog.base + addr i) := fun hw => by
    apply apart _ hw
    rw [hbase, hsize] at hfit
    have hi' : i < 152 := hsize ▸ hi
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

private theorem one {e : Env} {s t : State} {ev : Event} {i : Fin 38}
    (hi : Image e) (hc : e.prog.CodeLoaded s.mem) (hr : s.status = .Running)
    (hp : s.pc = pcAt e i.val) (noRet : isReturn (instrs)[i.val]! = false)
    (noCall : isCall (instrs)[i.val]! = false)
    (step : e.prog.evalInst (instrs)[i.val]! s = t)
    (observed : event (instrs)[i.val]! s = ev) : Fragment e s t ev := by
  intro f events walk
  have hw := dwalk_flat_step (prog := e.prog) (mkEv := e.mkEvent) (t := f) (evs := events)
    hr (fetch hi hc hp) noRet noCall
  rw [step, show e.mkEvent (instrs)[i.val]! s = ev by rw [hi.mkEvent, observed]] at hw
  exact hw walk


private structure Ready (e : Env) (a : Args) (i : Nat) (s : State) : Prop where
  pc : s.pc = pcAt e i
  running : s.status = .Running
  mem : s.mem = e.state.mem
  sp : s.sp = e.state.sp
  fp : floatingState s = floatingState e.state
  right : get s 1 = addr a.query
  out : get s 2 = addr a.out
  saved : ∀ k, (k = 6 ∨ k = 7 ∨ 18 ≤ k) → k ≤ 30 → get s k = get e.state k

def quiet (e : Env) (i : Nat) : Event := ⟨pcAt e i, e.state.sp, [], none⟩


def finishLog (e : Env) (a : Args) : List Event :=
  [⟨pcAt e 35,e.state.sp,[⟨true,addr a.out,8⟩],none⟩, quiet e 36, quiet e 37]

def Runs (e : Env) (m : Lantern.Reference.Memory) (a : Args) (s : State)
    (n : Nat) (log : List Event) : Prop :=
  ∃ f, DWalk e.prog e.mkEvent 0 s f log ∧ machine.returned e f ∧
    (get f 0).toNat = Status.OK ∧ HoldsU64 f.mem.read8 a.out n ∧
    (∀ p, ¬contract.writable m a p → f.mem.read8 p = m p) ∧
    get f 6 = get e.state 6 ∧ get f 7 = get e.state 7 ∧
    f.mem = e.state.mem.write64 (addr a.out) (addr n)

private theorem apartReg {k j : Nat} (lo : (k = 6 ∨ k = 7 ∨ 18 ≤ k)) (hi : k ≤ 30) (small : j = 0 ∨ 9 ≤ j ∧ j < 18) :
    BitVec.ofNat 5 k ≠ BitVec.ofNat 5 j := by
  intro heq
  have h := congrArg BitVec.toNat heq
  simp only [BitVec.toNat_ofNat] at h
  omega

private theorem bump (p : Program) (s : State) :
    p.evalInst (immOp .ADD 10 10 1) s = (put s 10 (get s 10 + 1)).advancePC := by
  simp [Program.evalInst, execInstWithSvc, evalAddSub, State.writeReg,
    State.readReg, addWithCarry64_false_res]


private theorem finish {e : Env} {m : Lantern.Reference.Memory} {a : Args}
    (he : Entry m a) (ha : admitted e m a) (b : State) (h : Ready e a 35 b)
    (n : Nat) (bound : n < 2^64) (index : get b 17 = addr n) :
    Runs e m a b n (finishLog e a) := by
  let val := addr n
  let c := (b.setMem (e.state.mem.write64 (addr a.out) val)).advancePC
  let d := (put c 0 0).advancePC
  let f := d.setPC (ret e)
  have loaded : e.prog.CodeLoaded b.mem := h.mem.symm ▸ ha.2.loaded
  have loaded' : e.prog.CodeLoaded c.mem :=
    codeAfterStore ha.1 he.outFits val ha.2.dataApart ha.2.loaded
  have pb := h.pc
  have pc : c.pc = pcAt e 36 :=
    advancePcAt (s := b.setMem (e.state.mem.write64 (addr a.out) val)) pb
  have pd : d.pc = pcAt e 37 := advancePcAt (s := put c 0 0) pc
  have out := h.out
  have store : e.prog.evalInst publish b = c := by
    have perm : b.mem.canWrite (get b 2) 8 = true := by
      rw [out,show b.mem = e.state.mem from h.mem]
      exact canWrite8_of_canWrite1 _ _ (fun _ hj => (ha.2.writePerm _
        (addr_within_sub he.outFits (by decide : 0 + 8 ≤ 8) hj)).2)
    rw [storeStep _ _ perm,out,show b.mem = e.state.mem from h.mem,
      index]
  have saved (k : Nat) (lo : (k = 6 ∨ k = 7 ∨ 18 ≤ k)) (up : k ≤ 30) : get d k = get e.state k := by
    have same : get c k = get b k := rfl
    simp only [d,getNext,getPutOther _ _ _ _ (apartReg lo up (Or.inl rfl : 0 = 0 ∨ 9 ≤ 0 ∧ 0 < 18)),same]
    exact h.saved k lo up
  have last : e.prog.evalInst retInst d = f := by
    rw [retStep,saved 30 (by decide) (by decide)]
    rfl
  have hit := fetch (s := d) (i := ⟨37,by decide⟩) ha.1 loaded' pd
  change _ = some retInst at hit
  have done := DWalk.last (s := d) (prog := e.prog) (mkEv := e.mkEvent) h.running
    hit (by rfl) (by rw [last]; exact h.running)
  have obs : e.mkEvent retInst d = quiet e 37 := by
    rw [ha.1.mkEvent]
    exact Event.mk.injEq .. |>.mpr ⟨pd,h.sp,rfl,rfl⟩
  rw [last,obs] at done

  have second : Fragment e b c ⟨pcAt e 35,e.state.sp,[⟨true,addr a.out,8⟩],none⟩ := by
    apply one (s := b) (i := ⟨35,by decide⟩) ha.1 loaded h.running pb rfl rfl store
    exact Event.mk.injEq .. |>.mpr ⟨pb,h.sp,congrArg (fun p => [DataAccess.mk true p 8])
        ((BitVec.add_zero (get b 2)).trans out),rfl⟩
  have third : Fragment e c d (quiet e 36) :=
    one (s := c) (i := ⟨36,by decide⟩) ha.1 loaded' h.running pc rfl rfl
      (movZStep e.prog c 0 0) (Event.mk.injEq .. |>.mpr ⟨pc,h.sp,rfl,rfl⟩)
  refine ⟨f,second _ _ (third _ _ done),⟨⟨rfl,h.sp,?_,?_⟩,h.fp⟩,?_,?_,?_,?_⟩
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
  · exact ⟨saved 6 (by decide) (by decide),saved 7 (by decide) (by decide),rfl⟩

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
    (dst base off p : Nat) (small : 9 ≤ dst ∧ dst < 18)
    (hi : i < 38) (op : instrs[i]! = field dst base (addr off))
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
      simp only [b,getNext,getPutOther _ _ _ _ (apartReg lo up (Or.inr small)),h.saved j lo up]

private theorem logicalStep {e : Env} {m : Lantern.Reference.Memory} {a : Args}
    (ha : admitted e m a) {s : State} {i : Nat} (h : Ready e a i s)
    (dst : Nat) (v : BitVec 64) (small : 9 ≤ dst ∧ dst < 18)
    (hi : i < 38) (op : Instr) (hw : instrs[i]! = op)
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
      simp only [b,getNext,getPutOther _ _ _ _ (apartReg lo up (Or.inr small)),h.saved j lo up]



private theorem miss {e : Env} {m : Lantern.Reference.Memory} {a : Args}
    (he : Entry m a) (ha : admitted e m a) (s : State) (h : Ready e a 34 s) :
    Runs e m a s missing (quiet e 34 :: finishLog e a) := by
  let b := (put s 17 (addr missing)).advancePC
  have op : e.prog.evalInst absent s = b := by rfl
  have first : Fragment e s b (quiet e 34) :=
    one (i := ⟨34,by decide⟩) ha.1 (h.mem.symm ▸ ha.2.loaded) h.running h.pc rfl rfl op
      (Event.mk.injEq .. |>.mpr ⟨h.pc,h.sp,rfl,rfl⟩)
  have B : Ready e a 35 b := by
    refine ⟨advancePcAt (s := put s 17 _) h.pc,h.running,h.mem,h.sp,h.fp,?_,?_,?_⟩
    · simp (config := {decide := true}) only [b,getNext,getPutOther,h.right]
    · simp (config := {decide := true}) only [b,getNext,getPutOther,h.out]
    · intro j lo up
      simp only [b,getNext,getPutOther _ _ _ _ (apartReg lo up (by decide : 17 = 0 ∨ 9 ≤ 17 ∧ 17 < 18)),h.saved j lo up]
  obtain ⟨f,walk,post⟩ := finish he ha b B missing (by decide)
    (by simp only [b,getNext,getPutSame _ 17 _ (by decide)])
  exact ⟨f,first _ _ walk,post⟩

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


private theorem condNE (x y : BitVec 64) :
    ConditionHolds .NE (AddWithCarry64 x (~~~y) true).2 = decide (x ≠ y) := by
  change (!(ConditionHolds .EQ (AddWithCarry64 x (~~~y) true).2)) = _
  simp [condEQ]

private theorem rowAddrStep (p : Program) (s : State) :
    p.evalInst rowAddr s = (put s 13 (get s 16 + get s 17 * get s 13)).advancePC := by rfl
private theorem maskedStep (p : Program) (s : State) :
    p.evalInst masked s = (put s 10 (get s 10 &&& get s 9)).advancePC := by
  simp [Program.evalInst,execInstWithSvc,evalLogical,shiftVal,shift64,State.readReg64,State.writeReg,State.readReg]
  <;> rfl
private theorem subtractStep (p : Program) (s : State) :
    p.evalInst (immOp .SUB 11 11 1) s = (put s 11 (get s 11 - 1#64)).advancePC := by
  change (put s 11 (AddWithCarry64 (get s 11) (~~~1#64) true).1).advancePC = _
  rw [subResult]

private theorem subTo9 (p : Program) (s : State) :
    p.evalInst (immOp .SUB 9 11 1) s = (put s 9 (get s 11 - 1#64)).advancePC := by
  change (put s 9 (AddWithCarry64 (get s 11) (~~~1#64) true).1).advancePC = _
  rw [subResult]

private theorem subTo17 (p : Program) (s : State) :
    p.evalInst (immOp .SUB 17 17 1) s = (put s 17 (get s 17 - 1#64)).advancePC := by
  change (put s 17 (AddWithCarry64 (get s 17) (~~~1#64) true).1).advancePC = _
  rw [subResult]

private theorem indexedStep (p : Program) (s : State)
    (hr : s.mem.canRead (get s 12 + (get s 10 <<< (3 : Nat))) 8 = true) :
    p.evalInst indexed s =
      (put s 17 (s.mem.read64 (get s 12 + (get s 10 <<< (3 : Nat))))).advancePC := by
  change s.mem.canRead (s.readReg64 (.gpr 12#5) + (s.readReg64 (.gpr 10#5) <<< (3 : Nat))) 8 = true at hr
  simp [Program.evalInst, execInstWithSvc, execLdr, checkAddrSPAligned, checkRegSPAligned,
    evalAddrMode, AddrMode.baseReg, MemWidth.bytes, Memory.readSized, argReg, extendVal,hr]
  <;> rfl

private theorem indexedAccess (s : State) :
    dataAccesses indexed s = [⟨false,get s 12 + (get s 10 <<< (3 : Nat)),8⟩] := by rfl


def scanAdvance (e : Env) (a : Args) (n : Nat) (tail : List Event) :=
  quiet e 29 :: quiet e 30 :: (if n = 0 then quiet e 34 :: finishLog e a else quiet e 31 :: quiet e 32 :: quiet e 33 ::
      tail)

def scanTest3 (e : Env) (m : Lantern.Reference.Memory) (a : Args) (i : Nat) (tail : List Event) :=
  readLog e 25 (rowBase m a i+24) :: readLog e 26 (a.query+24) :: quiet e 27 ::
      quiet e 28 :: (if u64At m (rowBase m a i+24) = u64At m (a.query+24) then finishLog e a else tail)

def scanTest2 (e : Env) (m : Lantern.Reference.Memory) (a : Args) (i : Nat) (tail : List Event) :=
  readLog e 21 (rowBase m a i+16) :: readLog e 22 (a.query+16) :: quiet e 23 ::
      quiet e 24 :: (if u64At m (rowBase m a i+16) = u64At m (a.query+16) then scanTest3 e m a i tail else tail)

def scanTest1 (e : Env) (m : Lantern.Reference.Memory) (a : Args) (i : Nat) (tail : List Event) :=
  readLog e 17 (rowBase m a i+8) :: readLog e 18 (a.query+8) :: quiet e 19 ::
      quiet e 20 :: (if u64At m (rowBase m a i+8) = u64At m (a.query+8) then scanTest2 e m a i tail else tail)

def scanTest0 (e : Env) (m : Lantern.Reference.Memory) (a : Args) (i : Nat) (tail : List Event) :=
  quiet e 10 :: quiet e 11 :: quiet e 12 ::
      readLog e 13 (rowBase m a i+0) :: readLog e 14 (a.query+0) :: quiet e 15 ::
      quiet e 16 :: (if u64At m (rowBase m a i+0) = u64At m (a.query+0) then scanTest1 e m a i tail else tail)

def scan (e : Env) (m : Lantern.Reference.Memory) (a : Args) : Nat → Nat → List Event
  | _, 0 => quiet e 34 :: finishLog e a
  | i, n+1 => readLog e 8 (bucket a i) :: quiet e 9 :: (if stored m a i = 0 then quiet e 34 :: finishLog e a else
      scanTest0 e m a i (scanAdvance e a n (scan e m a ((i+1)%a.count) n)))

def footprint (e : Env) (m : Lantern.Reference.Memory) (a : Args) :=
  readLog e 0 (a.table+40) :: quiet e 1 :: readLog e 2 (a.table+48) ::
      quiet e 3 :: readLog e 4 (a.table+24) :: quiet e 5 ::
      readLog e 6 (a.query+0) :: quiet e 7 :: scan e m a (start m a) a.count


private def Chain (e : Env) (m : Lantern.Reference.Memory) (a : Args) (i n : Nat) :=
  ∀ s, Ready e a 8 s → get s 9 = addr a.count - 1 →
    get s 10 = addr i → get s 11 = addr (n+1) → get s 12 = addr (a.table+a.roots) → get s 16 = addr (a.table+a.slots) →
    Runs e m a s (search m a i (n+1)) (scan e m a i (n+1))



private theorem inspect3 {e : Env} {m : Lantern.Reference.Memory} {a : Args}
    (he : Entry m a) (ha : admitted e m a) (i n v : Nat)
    (tail : List Event) (lt : i < a.count) (nz : stored m a i ≠ 0)
    (reject : ∀ t, Ready e a 29 t → get t 9 = addr a.count - 1 →
      get t 10 = addr i → get t 11 = addr (n+1) → get t 12 = addr (a.table+a.roots) → get t 16 = addr (a.table+a.slots) → Runs e m a t v tail)
    (s25 : State) (H25 : Ready e a 25 s25)
    (cnt : get s25 9 = addr a.count - 1)
    (ix : get s25 10 = addr i)
    (left : get s25 11 = addr (n+1))
    (roots : get s25 12 = addr (a.table+a.roots))
    (slots : get s25 16 = addr (a.table+a.slots))
    (row : get s25 13 = addr (rowBase m a i))
    (idx : get s25 17 = addr (index m a i)) :
    Runs e m a s25 (if u64At m (rowBase m a i+24) = u64At m (a.query+24) then index m a i else v) (scanTest3 e m a i tail) := by
  let s26 := (put s25 14 (addr (u64At m (rowBase m a i+24)))).advancePC
  obtain ⟨step25,H26⟩ := readStep ha (s := s25) H25 14 13 24 (rowBase m a i+24)
    (by decide) (by decide) rfl (by simp (config := {decide := true}) only [getPc, getPS, getNext, getPutSame, getPutOther, row, ← BitVec.ofNat_add]) (by
      intro j hj
      rw [rowBase,slot,Nat.add_assoc a.table a.slots,Nat.add_assoc a.table]
      exact Or.inl (addr_within_sub he.tableFit
        (show a.slots+index m a i*104+24+8 ≤ a.extent by have := fitRow he lt nz;omega) hj))
  let s27 := (put s26 15 (addr (u64At m (a.query+24)))).advancePC
  obtain ⟨step26,H27⟩ := readStep ha (s := s26) H26 15 1 24 (a.query+24)
    (by decide) (by decide) rfl (by rw [H26.right,← BitVec.ofNat_add]) (fun _ hj => Or.inr (addr_within_sub he.queryFit (by decide : 24+8 ≤ 32) hj))
  let s28 := (s27.setPState (AddWithCarry64 (addr (u64At m (rowBase m a i+24))) (~~~(addr (u64At m (a.query+24)))) true).2).advancePC
  have cmp27 : e.prog.evalInst (regOp .SUBS .xzr (r 14) (r 15)) s27 = s28 := by
    rw [cmpStep]
    simp (config := {decide := true}) only [s27, s26, getPc, getPS, getNext, getPutSame, getPutOther, s28]
    <;> rfl
  have step27 : Fragment e s27 s28 (quiet e 27) :=
    one (s := s27) (i := ⟨27,by decide⟩) ha.1 (H27.mem.symm ▸ ha.2.loaded) H27.running H27.pc
      rfl rfl cmp27 (Event.mk.injEq .. |>.mpr ⟨H27.pc,H27.sp,rfl,rfl⟩)
  have H28 : Ready e a 28 s28 :=
    H27.flags _
  have step28 : Fragment e s28 (e.prog.evalInst (.bCond .EQ 28) s28) (quiet e 28) :=
    one (s := s28) (i := ⟨28,by decide⟩) ha.1 (H28.mem.symm ▸ ha.2.loaded) H28.running H28.pc
      rfl rfl rfl (Event.mk.injEq .. |>.mpr ⟨H28.pc,H28.sp,rfl,rfl⟩)
  have br28 : e.prog.evalInst (.bCond .EQ 28) s28 =
      if u64At m (rowBase m a i+24) = u64At m (a.query+24) then s28.setPC (s28.pc+28) else s28.advancePC := by
    change (if ConditionHolds .EQ (AddWithCarry64 (addr (u64At m (rowBase m a i+24))) (~~~(addr (u64At m (a.query+24)))) true).2 then s28.setPC (s28.pc+28) else s28.advancePC) = _
    rw [condEQ]
    simp only [decide_eq_true_eq, ne_eq, ← BitVec.toNat_inj,word,ite_not]
  rw [br28] at step28
  unfold scanTest3
  by_cases ok : u64At m (rowBase m a i+24) = u64At m (a.query+24)
  · rw [ite_eq_left ok] at step28
    simp only [ok,true_and, ite_true]
    let s29 := s28.setPC (s28.pc+28)
    have H29 : Ready e a 35 s29 := H28.jump 28 (by decide)
    obtain ⟨f,walk,post⟩ := finish he ha _ H29 (index m a i) (indexBound m a i)
        (by simp (config := {decide := true}) only [s29, s28, s27, s26, getPc, getPS, getNext, getPutSame, getPutOther, idx])
    exact ⟨f,step25 _ _ (step26 _ _ (step27 _ _ (step28 _ _ (walk)))),post⟩

  · rw [ite_eq_right ok] at step28
    simp only [ok,false_and, ite_false]
    let s29 := s28.advancePC
    have H29 : Ready e a 29 s29 := H28.follow
    obtain ⟨f,walk,post⟩ := reject _ H29
        (by simp (config := {decide := true}) only [s29, s28, s27, s26, getPc, getPS, getNext, getPutSame, getPutOther, cnt] <;> rfl)
        (by simp (config := {decide := true}) only [s29, s28, s27, s26, getPc, getPS, getNext, getPutSame, getPutOther, ix] <;> rfl)
        (by simp (config := {decide := true}) only [s29, s28, s27, s26, getPc, getPS, getNext, getPutSame, getPutOther, left] <;> rfl)
        (by simp (config := {decide := true}) only [s29, s28, s27, s26, getPc, getPS, getNext, getPutSame, getPutOther, roots] <;> rfl)
        (by simp (config := {decide := true}) only [s29, s28, s27, s26, getPc, getPS, getNext, getPutSame, getPutOther, slots] <;> rfl)
    exact ⟨f,step25 _ _ (step26 _ _ (step27 _ _ (step28 _ _ (walk)))),post⟩

private theorem inspect2 {e : Env} {m : Lantern.Reference.Memory} {a : Args}
    (he : Entry m a) (ha : admitted e m a) (i n v : Nat)
    (tail : List Event) (lt : i < a.count) (nz : stored m a i ≠ 0)
    (reject : ∀ t, Ready e a 29 t → get t 9 = addr a.count - 1 →
      get t 10 = addr i → get t 11 = addr (n+1) → get t 12 = addr (a.table+a.roots) → get t 16 = addr (a.table+a.slots) → Runs e m a t v tail)
    (s21 : State) (H21 : Ready e a 21 s21)
    (cnt : get s21 9 = addr a.count - 1)
    (ix : get s21 10 = addr i)
    (left : get s21 11 = addr (n+1))
    (roots : get s21 12 = addr (a.table+a.roots))
    (slots : get s21 16 = addr (a.table+a.slots))
    (row : get s21 13 = addr (rowBase m a i))
    (idx : get s21 17 = addr (index m a i)) :
    Runs e m a s21 (if u64At m (rowBase m a i+16) = u64At m (a.query+16) ∧ u64At m (rowBase m a i+24) = u64At m (a.query+24) then index m a i else v) (scanTest2 e m a i tail) := by
  let s22 := (put s21 14 (addr (u64At m (rowBase m a i+16)))).advancePC
  obtain ⟨step21,H22⟩ := readStep ha (s := s21) H21 14 13 16 (rowBase m a i+16)
    (by decide) (by decide) rfl (by simp (config := {decide := true}) only [getPc, getPS, getNext, getPutSame, getPutOther, row, ← BitVec.ofNat_add]) (by
      intro j hj
      rw [rowBase,slot,Nat.add_assoc a.table a.slots,Nat.add_assoc a.table]
      exact Or.inl (addr_within_sub he.tableFit
        (show a.slots+index m a i*104+16+8 ≤ a.extent by have := fitRow he lt nz;omega) hj))
  let s23 := (put s22 15 (addr (u64At m (a.query+16)))).advancePC
  obtain ⟨step22,H23⟩ := readStep ha (s := s22) H22 15 1 16 (a.query+16)
    (by decide) (by decide) rfl (by rw [H22.right,← BitVec.ofNat_add]) (fun _ hj => Or.inr (addr_within_sub he.queryFit (by decide : 16+8 ≤ 32) hj))
  let s24 := (s23.setPState (AddWithCarry64 (addr (u64At m (rowBase m a i+16))) (~~~(addr (u64At m (a.query+16)))) true).2).advancePC
  have cmp23 : e.prog.evalInst (regOp .SUBS .xzr (r 14) (r 15)) s23 = s24 := by
    rw [cmpStep]
    simp (config := {decide := true}) only [s23, s22, getPc, getPS, getNext, getPutSame, getPutOther, s24]
    <;> rfl
  have step23 : Fragment e s23 s24 (quiet e 23) :=
    one (s := s23) (i := ⟨23,by decide⟩) ha.1 (H23.mem.symm ▸ ha.2.loaded) H23.running H23.pc
      rfl rfl cmp23 (Event.mk.injEq .. |>.mpr ⟨H23.pc,H23.sp,rfl,rfl⟩)
  have H24 : Ready e a 24 s24 :=
    H23.flags _
  have step24 : Fragment e s24 (e.prog.evalInst (.bCond .NE 20) s24) (quiet e 24) :=
    one (s := s24) (i := ⟨24,by decide⟩) ha.1 (H24.mem.symm ▸ ha.2.loaded) H24.running H24.pc
      rfl rfl rfl (Event.mk.injEq .. |>.mpr ⟨H24.pc,H24.sp,rfl,rfl⟩)
  have br24 : e.prog.evalInst (.bCond .NE 20) s24 =
      if u64At m (rowBase m a i+16) = u64At m (a.query+16) then s24.advancePC else s24.setPC (s24.pc+20) := by
    change (if ConditionHolds .NE (AddWithCarry64 (addr (u64At m (rowBase m a i+16))) (~~~(addr (u64At m (a.query+16)))) true).2 then s24.setPC (s24.pc+20) else s24.advancePC) = _
    rw [condNE]
    simp only [decide_eq_true_eq, ne_eq, ← BitVec.toNat_inj,word,ite_not]
  rw [br24] at step24
  unfold scanTest2
  by_cases ok : u64At m (rowBase m a i+16) = u64At m (a.query+16)
  · rw [ite_eq_left ok] at step24
    simp only [ok,true_and, ite_true]
    let s25 := s24.advancePC
    have H25 : Ready e a 25 s25 := H24.follow
    obtain ⟨f,walk,post⟩ := inspect3 he ha i n v tail lt nz reject _ H25
        (by simp (config := {decide := true}) only [s25, s24, s23, s22, getPc, getPS, getNext, getPutSame, getPutOther, cnt] <;> rfl)
        (by simp (config := {decide := true}) only [s25, s24, s23, s22, getPc, getPS, getNext, getPutSame, getPutOther, ix] <;> rfl)
        (by simp (config := {decide := true}) only [s25, s24, s23, s22, getPc, getPS, getNext, getPutSame, getPutOther, left] <;> rfl)
        (by simp (config := {decide := true}) only [s25, s24, s23, s22, getPc, getPS, getNext, getPutSame, getPutOther, roots] <;> rfl)
        (by simp (config := {decide := true}) only [s25, s24, s23, s22, getPc, getPS, getNext, getPutSame, getPutOther, slots] <;> rfl)
        (by simp (config := {decide := true}) only [s25, s24, s23, s22, getPc, getPS, getNext, getPutSame, getPutOther, row] <;> rfl)
        (by simp (config := {decide := true}) only [s25, s24, s23, s22, getPc, getPS, getNext, getPutSame, getPutOther, idx] <;> rfl)
    exact ⟨f,step21 _ _ (step22 _ _ (step23 _ _ (step24 _ _ (walk)))),post⟩

  · rw [ite_eq_right ok] at step24
    simp only [ok,false_and, ite_false]
    let s25 := s24.setPC (s24.pc+20)
    have H25 : Ready e a 29 s25 := H24.jump 20 (by decide)
    obtain ⟨f,walk,post⟩ := reject _ H25
        (by simp (config := {decide := true}) only [s25, s24, s23, s22, getPc, getPS, getNext, getPutSame, getPutOther, cnt] <;> rfl)
        (by simp (config := {decide := true}) only [s25, s24, s23, s22, getPc, getPS, getNext, getPutSame, getPutOther, ix] <;> rfl)
        (by simp (config := {decide := true}) only [s25, s24, s23, s22, getPc, getPS, getNext, getPutSame, getPutOther, left] <;> rfl)
        (by simp (config := {decide := true}) only [s25, s24, s23, s22, getPc, getPS, getNext, getPutSame, getPutOther, roots] <;> rfl)
        (by simp (config := {decide := true}) only [s25, s24, s23, s22, getPc, getPS, getNext, getPutSame, getPutOther, slots] <;> rfl)
    exact ⟨f,step21 _ _ (step22 _ _ (step23 _ _ (step24 _ _ (walk)))),post⟩

private theorem inspect1 {e : Env} {m : Lantern.Reference.Memory} {a : Args}
    (he : Entry m a) (ha : admitted e m a) (i n v : Nat)
    (tail : List Event) (lt : i < a.count) (nz : stored m a i ≠ 0)
    (reject : ∀ t, Ready e a 29 t → get t 9 = addr a.count - 1 →
      get t 10 = addr i → get t 11 = addr (n+1) → get t 12 = addr (a.table+a.roots) → get t 16 = addr (a.table+a.slots) → Runs e m a t v tail)
    (s17 : State) (H17 : Ready e a 17 s17)
    (cnt : get s17 9 = addr a.count - 1)
    (ix : get s17 10 = addr i)
    (left : get s17 11 = addr (n+1))
    (roots : get s17 12 = addr (a.table+a.roots))
    (slots : get s17 16 = addr (a.table+a.slots))
    (row : get s17 13 = addr (rowBase m a i))
    (idx : get s17 17 = addr (index m a i)) :
    Runs e m a s17 (if u64At m (rowBase m a i+8) = u64At m (a.query+8) ∧ u64At m (rowBase m a i+16) = u64At m (a.query+16) ∧ u64At m (rowBase m a i+24) = u64At m (a.query+24) then index m a i else v) (scanTest1 e m a i tail) := by
  let s18 := (put s17 14 (addr (u64At m (rowBase m a i+8)))).advancePC
  obtain ⟨step17,H18⟩ := readStep ha (s := s17) H17 14 13 8 (rowBase m a i+8)
    (by decide) (by decide) rfl (by simp (config := {decide := true}) only [getPc, getPS, getNext, getPutSame, getPutOther, row, ← BitVec.ofNat_add]) (by
      intro j hj
      rw [rowBase,slot,Nat.add_assoc a.table a.slots,Nat.add_assoc a.table]
      exact Or.inl (addr_within_sub he.tableFit
        (show a.slots+index m a i*104+8+8 ≤ a.extent by have := fitRow he lt nz;omega) hj))
  let s19 := (put s18 15 (addr (u64At m (a.query+8)))).advancePC
  obtain ⟨step18,H19⟩ := readStep ha (s := s18) H18 15 1 8 (a.query+8)
    (by decide) (by decide) rfl (by rw [H18.right,← BitVec.ofNat_add]) (fun _ hj => Or.inr (addr_within_sub he.queryFit (by decide : 8+8 ≤ 32) hj))
  let s20 := (s19.setPState (AddWithCarry64 (addr (u64At m (rowBase m a i+8))) (~~~(addr (u64At m (a.query+8)))) true).2).advancePC
  have cmp19 : e.prog.evalInst (regOp .SUBS .xzr (r 14) (r 15)) s19 = s20 := by
    rw [cmpStep]
    simp (config := {decide := true}) only [s19, s18, getPc, getPS, getNext, getPutSame, getPutOther, s20]
    <;> rfl
  have step19 : Fragment e s19 s20 (quiet e 19) :=
    one (s := s19) (i := ⟨19,by decide⟩) ha.1 (H19.mem.symm ▸ ha.2.loaded) H19.running H19.pc
      rfl rfl cmp19 (Event.mk.injEq .. |>.mpr ⟨H19.pc,H19.sp,rfl,rfl⟩)
  have H20 : Ready e a 20 s20 :=
    H19.flags _
  have step20 : Fragment e s20 (e.prog.evalInst (.bCond .NE 36) s20) (quiet e 20) :=
    one (s := s20) (i := ⟨20,by decide⟩) ha.1 (H20.mem.symm ▸ ha.2.loaded) H20.running H20.pc
      rfl rfl rfl (Event.mk.injEq .. |>.mpr ⟨H20.pc,H20.sp,rfl,rfl⟩)
  have br20 : e.prog.evalInst (.bCond .NE 36) s20 =
      if u64At m (rowBase m a i+8) = u64At m (a.query+8) then s20.advancePC else s20.setPC (s20.pc+36) := by
    change (if ConditionHolds .NE (AddWithCarry64 (addr (u64At m (rowBase m a i+8))) (~~~(addr (u64At m (a.query+8)))) true).2 then s20.setPC (s20.pc+36) else s20.advancePC) = _
    rw [condNE]
    simp only [decide_eq_true_eq, ne_eq, ← BitVec.toNat_inj,word,ite_not]
  rw [br20] at step20
  unfold scanTest1
  by_cases ok : u64At m (rowBase m a i+8) = u64At m (a.query+8)
  · rw [ite_eq_left ok] at step20
    simp only [ok,true_and, ite_true]
    let s21 := s20.advancePC
    have H21 : Ready e a 21 s21 := H20.follow
    obtain ⟨f,walk,post⟩ := inspect2 he ha i n v tail lt nz reject _ H21
        (by simp (config := {decide := true}) only [s21, s20, s19, s18, getPc, getPS, getNext, getPutSame, getPutOther, cnt] <;> rfl)
        (by simp (config := {decide := true}) only [s21, s20, s19, s18, getPc, getPS, getNext, getPutSame, getPutOther, ix] <;> rfl)
        (by simp (config := {decide := true}) only [s21, s20, s19, s18, getPc, getPS, getNext, getPutSame, getPutOther, left] <;> rfl)
        (by simp (config := {decide := true}) only [s21, s20, s19, s18, getPc, getPS, getNext, getPutSame, getPutOther, roots] <;> rfl)
        (by simp (config := {decide := true}) only [s21, s20, s19, s18, getPc, getPS, getNext, getPutSame, getPutOther, slots] <;> rfl)
        (by simp (config := {decide := true}) only [s21, s20, s19, s18, getPc, getPS, getNext, getPutSame, getPutOther, row] <;> rfl)
        (by simp (config := {decide := true}) only [s21, s20, s19, s18, getPc, getPS, getNext, getPutSame, getPutOther, idx] <;> rfl)
    exact ⟨f,step17 _ _ (step18 _ _ (step19 _ _ (step20 _ _ (walk)))),post⟩

  · rw [ite_eq_right ok] at step20
    simp only [ok,false_and, ite_false]
    let s21 := s20.setPC (s20.pc+36)
    have H21 : Ready e a 29 s21 := H20.jump 36 (by decide)
    obtain ⟨f,walk,post⟩ := reject _ H21
        (by simp (config := {decide := true}) only [s21, s20, s19, s18, getPc, getPS, getNext, getPutSame, getPutOther, cnt] <;> rfl)
        (by simp (config := {decide := true}) only [s21, s20, s19, s18, getPc, getPS, getNext, getPutSame, getPutOther, ix] <;> rfl)
        (by simp (config := {decide := true}) only [s21, s20, s19, s18, getPc, getPS, getNext, getPutSame, getPutOther, left] <;> rfl)
        (by simp (config := {decide := true}) only [s21, s20, s19, s18, getPc, getPS, getNext, getPutSame, getPutOther, roots] <;> rfl)
        (by simp (config := {decide := true}) only [s21, s20, s19, s18, getPc, getPS, getNext, getPutSame, getPutOther, slots] <;> rfl)
    exact ⟨f,step17 _ _ (step18 _ _ (step19 _ _ (step20 _ _ (walk)))),post⟩

private theorem inspect0 {e : Env} {m : Lantern.Reference.Memory} {a : Args}
    (he : Entry m a) (ha : admitted e m a) (i n v : Nat)
    (tail : List Event) (lt : i < a.count) (nz : stored m a i ≠ 0)
    (reject : ∀ t, Ready e a 29 t → get t 9 = addr a.count - 1 →
      get t 10 = addr i → get t 11 = addr (n+1) → get t 12 = addr (a.table+a.roots) → get t 16 = addr (a.table+a.slots) → Runs e m a t v tail)
    (s10 : State) (H10 : Ready e a 10 s10)
    (cnt : get s10 9 = addr a.count - 1)
    (ix : get s10 10 = addr i)
    (left : get s10 11 = addr (n+1))
    (roots : get s10 12 = addr (a.table+a.roots))
    (slots : get s10 16 = addr (a.table+a.slots))
    (raw : get s10 17 = addr (stored m a i)) :
    Runs e m a s10 (if u64At m (rowBase m a i+0) = u64At m (a.query+0) ∧ u64At m (rowBase m a i+8) = u64At m (a.query+8) ∧ u64At m (rowBase m a i+16) = u64At m (a.query+16) ∧ u64At m (rowBase m a i+24) = u64At m (a.query+24) then index m a i else v) (scanTest0 e m a i tail) := by
  let s11 := (put s10 17 (addr (index m a i))).advancePC
  have eval10 : e.prog.evalInst (immOp .SUB 17 17 1) s10 = s11 := by
    rw [subTo17]
    simp (config := {decide := true}) only [getPc, getPS, getNext, getPutSame, getPutOther, s11, raw, indexSub m a i nz]
    <;> rfl
  obtain ⟨step10,H11⟩ := logicalStep ha (s := s10) H10 17 (addr (index m a i))
    (by decide) (by decide) (immOp .SUB 17 17 1) rfl eval10 (Event.mk.injEq .. |>.mpr ⟨H10.pc,H10.sp,rfl,rfl⟩) rfl rfl
  let s12 := (put s11 13 (104)).advancePC
  have eval11 : e.prog.evalInst (movZ 13 104) s11 = s12 := by
    exact movZStep _ _ 13 104
  obtain ⟨step11,H12⟩ := logicalStep ha (s := s11) H11 13 (104)
    (by decide) (by decide) (movZ 13 104) rfl eval11 (Event.mk.injEq .. |>.mpr ⟨H11.pc,H11.sp,rfl,rfl⟩) rfl rfl
  let s13 := (put s12 13 (addr (rowBase m a i))).advancePC
  have eval12 : e.prog.evalInst (rowAddr) s12 = s13 := by
    rw [rowAddrStep]
    simp (config := {decide := true}) only [s12, s11, getPc, getPS, getNext, getPutSame, getPutOther, s13, slots, rowBase, slot, BitVec.ofNat_add, BitVec.ofNat_mul]
    <;> rfl
  obtain ⟨step12,H13⟩ := logicalStep ha (s := s12) H12 13 (addr (rowBase m a i))
    (by decide) (by decide) (rowAddr) rfl eval12 (Event.mk.injEq .. |>.mpr ⟨H12.pc,H12.sp,rfl,rfl⟩) rfl rfl
  have row : get s13 13 = addr (rowBase m a i) := by simp (config := {decide := true}) only [s13, s12, s11, getPc, getPS, getNext, getPutSame, getPutOther]
  let s14 := (put s13 14 (addr (u64At m (rowBase m a i+0)))).advancePC
  obtain ⟨step13,H14⟩ := readStep ha (s := s13) H13 14 13 0 (rowBase m a i+0)
    (by decide) (by decide) rfl (by simp (config := {decide := true}) only [getPc, getPS, getNext, getPutSame, getPutOther, row, ← BitVec.ofNat_add]) (by
      intro j hj
      rw [rowBase,slot,Nat.add_assoc a.table a.slots,Nat.add_assoc a.table]
      exact Or.inl (addr_within_sub he.tableFit
        (show a.slots+index m a i*104+0+8 ≤ a.extent by have := fitRow he lt nz;omega) hj))
  let s15 := (put s14 15 (addr (u64At m (a.query+0)))).advancePC
  obtain ⟨step14,H15⟩ := readStep ha (s := s14) H14 15 1 0 (a.query+0)
    (by decide) (by decide) rfl (by rw [H14.right,← BitVec.ofNat_add]) (fun _ hj => Or.inr (addr_within_sub he.queryFit (by decide : 0+8 ≤ 32) hj))
  let s16 := (s15.setPState (AddWithCarry64 (addr (u64At m (rowBase m a i+0))) (~~~(addr (u64At m (a.query+0)))) true).2).advancePC
  have cmp15 : e.prog.evalInst (regOp .SUBS .xzr (r 14) (r 15)) s15 = s16 := by
    rw [cmpStep]
    simp (config := {decide := true}) only [s15, s14, s13, s12, s11, getPc, getPS, getNext, getPutSame, getPutOther, s16]
    <;> rfl
  have step15 : Fragment e s15 s16 (quiet e 15) :=
    one (s := s15) (i := ⟨15,by decide⟩) ha.1 (H15.mem.symm ▸ ha.2.loaded) H15.running H15.pc
      rfl rfl cmp15 (Event.mk.injEq .. |>.mpr ⟨H15.pc,H15.sp,rfl,rfl⟩)
  have H16 : Ready e a 16 s16 :=
    H15.flags _
  have step16 : Fragment e s16 (e.prog.evalInst (.bCond .NE 52) s16) (quiet e 16) :=
    one (s := s16) (i := ⟨16,by decide⟩) ha.1 (H16.mem.symm ▸ ha.2.loaded) H16.running H16.pc
      rfl rfl rfl (Event.mk.injEq .. |>.mpr ⟨H16.pc,H16.sp,rfl,rfl⟩)
  have br16 : e.prog.evalInst (.bCond .NE 52) s16 =
      if u64At m (rowBase m a i+0) = u64At m (a.query+0) then s16.advancePC else s16.setPC (s16.pc+52) := by
    change (if ConditionHolds .NE (AddWithCarry64 (addr (u64At m (rowBase m a i+0))) (~~~(addr (u64At m (a.query+0)))) true).2 then s16.setPC (s16.pc+52) else s16.advancePC) = _
    rw [condNE]
    simp only [decide_eq_true_eq, ne_eq, ← BitVec.toNat_inj,word,ite_not]
  rw [br16] at step16
  unfold scanTest0
  by_cases ok : u64At m (rowBase m a i+0) = u64At m (a.query+0)
  · rw [ite_eq_left ok] at step16
    simp only [ok,true_and, ite_true]
    let s17 := s16.advancePC
    have H17 : Ready e a 17 s17 := H16.follow
    obtain ⟨f,walk,post⟩ := inspect1 he ha i n v tail lt nz reject _ H17
        (by simp (config := {decide := true}) only [s17, s16, s15, s14, s13, s12, s11, getPc, getPS, getNext, getPutSame, getPutOther, cnt] <;> rfl)
        (by simp (config := {decide := true}) only [s17, s16, s15, s14, s13, s12, s11, getPc, getPS, getNext, getPutSame, getPutOther, ix] <;> rfl)
        (by simp (config := {decide := true}) only [s17, s16, s15, s14, s13, s12, s11, getPc, getPS, getNext, getPutSame, getPutOther, left] <;> rfl)
        (by simp (config := {decide := true}) only [s17, s16, s15, s14, s13, s12, s11, getPc, getPS, getNext, getPutSame, getPutOther, roots] <;> rfl)
        (by simp (config := {decide := true}) only [s17, s16, s15, s14, s13, s12, s11, getPc, getPS, getNext, getPutSame, getPutOther, slots] <;> rfl)
        (by simp (config := {decide := true}) only [s17, s16, s15, s14, s13, s12, s11, getPc, getPS, getNext, getPutSame, getPutOther, row] <;> rfl)
        (by simp (config := {decide := true}) only [s17, s16, s15, s14, s13, s12, s11, getPc, getPS, getNext, getPutSame, getPutOther, raw] <;> rfl)
    exact ⟨f,step10 _ _ (step11 _ _ (step12 _ _ (step13 _ _ (step14 _ _ (step15 _ _ (step16 _ _ (walk))))))),post⟩

  · rw [ite_eq_right ok] at step16
    simp only [ok,false_and, ite_false]
    let s17 := s16.setPC (s16.pc+52)
    have H17 : Ready e a 29 s17 := H16.jump 52 (by decide)
    obtain ⟨f,walk,post⟩ := reject _ H17
        (by simp (config := {decide := true}) only [s17, s16, s15, s14, s13, s12, s11, getPc, getPS, getNext, getPutSame, getPutOther, cnt] <;> rfl)
        (by simp (config := {decide := true}) only [s17, s16, s15, s14, s13, s12, s11, getPc, getPS, getNext, getPutSame, getPutOther, ix] <;> rfl)
        (by simp (config := {decide := true}) only [s17, s16, s15, s14, s13, s12, s11, getPc, getPS, getNext, getPutSame, getPutOther, left] <;> rfl)
        (by simp (config := {decide := true}) only [s17, s16, s15, s14, s13, s12, s11, getPc, getPS, getNext, getPutSame, getPutOther, roots] <;> rfl)
        (by simp (config := {decide := true}) only [s17, s16, s15, s14, s13, s12, s11, getPc, getPS, getNext, getPutSame, getPutOther, slots] <;> rfl)
    exact ⟨f,step10 _ _ (step11 _ _ (step12 _ _ (step13 _ _ (step14 _ _ (step15 _ _ (step16 _ _ (walk))))))),post⟩

private theorem advance {e : Env} {m : Lantern.Reference.Memory} {a : Args}
    (he : Entry m a) (ha : admitted e m a) (i n : Nat)
    (_lt : i < a.count) (bound : n+1 ≤ a.count)
    (next : ∀ j, n = j+1 → Chain e m a ((i+1)%a.count) j)
    (s29 : State) (H29 : Ready e a 29 s29)
    (cnt : get s29 9 = addr a.count - 1)
    (ix : get s29 10 = addr i)
    (left : get s29 11 = addr (n+1))
    (roots : get s29 12 = addr (a.table+a.roots))
    (slots : get s29 16 = addr (a.table+a.slots)) :
    Runs e m a s29 (search m a ((i+1)%a.count) n)
      (scanAdvance e a n (scan e m a ((i+1)%a.count) n)) := by
  have cap := countBound he
  have small : (addr n).toNat = n := Nat.mod_eq_of_lt (by omega)
  have zero : addr n = 0#64 ↔ n = 0 := by rw [← BitVec.toNat_inj,small]; rfl
  let s30 := (put s29 11 (addr n)).advancePC
  have eval29 : e.prog.evalInst (immOp .SUB 11 11 1) s29 = s30 := by
    rw [subtractStep]
    simp (config := {decide := true}) only [getPc, getPS, getNext, getPutSame, getPutOther, s30, left, BitVec.ofNat_add]
    <;> rw [show addr n + addr 1 - 1#64 = addr n by change addr n + 1#64 - 1#64 = addr n;bv_omega]
    <;> rfl
  obtain ⟨step29,H30⟩ := logicalStep ha (s := s29) H29 11 (addr n)
    (by decide) (by decide) (immOp .SUB 11 11 1) rfl eval29 (Event.mk.injEq .. |>.mpr ⟨H29.pc,H29.sp,rfl,rfl⟩) rfl rfl
  have step30 : Fragment e s30 (e.prog.evalInst (.cbz .W64 false (r 11) 16) s30) (quiet e 30) :=
    one (s := s30) (i := ⟨30,by decide⟩) ha.1 (H30.mem.symm ▸ ha.2.loaded) H30.running H30.pc
      rfl rfl rfl (Event.mk.injEq .. |>.mpr ⟨H30.pc,H30.sp,rfl,rfl⟩)
  have branch : e.prog.evalInst (.cbz .W64 false (r 11) 16) s30 =
      if n = 0 then s30.setPC (s30.pc+16) else s30.advancePC := by
    change (if (get s30 11 == 0#64) then _ else _) = _
    have dec : get s30 11 = addr n := by simp (config := {decide := true}) only [s30, getPc, getPS, getNext, getPutSame, getPutOther]
    simp only [dec,beq_iff_eq,zero]
  rw [branch] at step30
  unfold scanAdvance
  by_cases hn : n = 0
  · rw [ite_eq_left hn] at step30 ⊢
    rw [hn,empty]
    obtain ⟨f,walk,post⟩ := miss he ha _ (H30.jump 16 (j := 34) (by decide))
    exact ⟨f,step29 _ _ (step30 _ _ walk),post⟩
  rw [ite_eq_right hn] at step30 ⊢
  let s31 := s30.advancePC
  have H31 : Ready e a 31 s31 := H30.follow
  have recCall : ∀ t, Ready e a 8 t → get t 9 = addr a.count - 1 →
      get t 10 = addr ((i+1)%a.count) → get t 11 = addr n → get t 12 = addr (a.table+a.roots) → get t 16 = addr (a.table+a.slots) →
      Runs e m a t (search m a ((i+1)%a.count) n) (scan e m a ((i+1)%a.count) n) := by
    cases n with
    | zero => contradiction
    | succ k => exact next k rfl
  let s32 := (put s31 10 (addr (i+1))).advancePC
  have eval31 : e.prog.evalInst (immOp .ADD 10 10 1) s31 = s32 := by
    rw [bump]
    simp (config := {decide := true}) only [s31, s30, getPc, getPS, getNext, getPutSame, getPutOther, s32, ix, BitVec.ofNat_add]
    <;> rfl
  obtain ⟨step31,H32⟩ := logicalStep ha (s := s31) H31 10 (addr (i+1))
    (by decide) (by decide) (immOp .ADD 10 10 1) rfl eval31 (Event.mk.injEq .. |>.mpr ⟨H31.pc,H31.sp,rfl,rfl⟩) rfl rfl
  let s33 := (put s32 10 (addr ((i+1)%a.count))).advancePC
  have eval32 : e.prog.evalInst (masked) s32 = s33 := by
    rw [maskedStep]
    simp (config := {decide := true}) only [s32, s31, s30, getPc, getPS, getNext, getPutSame, getPutOther, s33, cnt, he.mask]
    <;> rfl
  obtain ⟨step32,H33⟩ := logicalStep ha (s := s32) H32 10 (addr ((i+1)%a.count))
    (by decide) (by decide) (masked) rfl eval32 (Event.mk.injEq .. |>.mpr ⟨H32.pc,H32.sp,rfl,rfl⟩) rfl rfl
  let s8 := s33.setPC (s33.pc + (-100))
  have step33 : Fragment e s33 s8 (quiet e 33) :=
    one (s := s33) (i := ⟨33,by decide⟩) ha.1 (H33.mem.symm ▸ ha.2.loaded) H33.running H33.pc
      rfl rfl rfl (Event.mk.injEq .. |>.mpr ⟨H33.pc,H33.sp,rfl,rfl⟩)
  have H8 : Ready e a 8 s8 := H33.jump (-100) (by decide)
  obtain ⟨f,walk,post⟩ := recCall _ H8
      (by simp (config := {decide := true}) only [s8, s33, s32, s31, s30, getPc, getPS, getNext, getPutSame, getPutOther, cnt] <;> rfl)
      (by simp (config := {decide := true}) only [s8, s33, s32, s31, s30, getPc, getPS, getNext, getPutSame, getPutOther, ix] <;> rfl)
      (by simp (config := {decide := true}) only [s8, s33, s32, s31, s30, getPc, getPS, getNext, getPutSame, getPutOther, left] <;> rfl)
      (by simp (config := {decide := true}) only [s8, s33, s32, s31, s30, getPc, getPS, getNext, getPutSame, getPutOther, roots] <;> rfl)
      (by simp (config := {decide := true}) only [s8, s33, s32, s31, s30, getPc, getPS, getNext, getPutSame, getPutOther, slots] <;> rfl)
  exact ⟨f,step29 _ _ (step30 _ _ (step31 _ _ (step32 _ _ (step33 _ _ (walk))))),post⟩

private theorem probe {e : Env} {m : Lantern.Reference.Memory} {a : Args}
    (he : Entry m a) (ha : admitted e m a) (i n : Nat) (lt : i < a.count) (bound : n+1 ≤ a.count)
    (next : ∀ j, n = j+1 → Chain e m a ((i+1)%a.count) j) :
    Chain e m a i n := by
  intro s8 H8 cnt ix left roots slots
  have scaled : addr i <<< (3 : Nat) = addr (i*8) := by
    rw [BitVec.shiftLeft_eq_mul_twoPow]
    exact (BitVec.ofNat_mul ..).symm
  have loc : get s8 12 + (get s8 10 <<< (3 : Nat)) = addr (bucket a i) := by
    rw [roots,ix,scaled,← BitVec.ofNat_add,bucket]
  have perm : s8.mem.canRead (get s8 12 + (get s8 10 <<< (3 : Nat))) 8 = true := by
    rw [loc,H8.mem,bucket,Nat.add_assoc]
    exact canRead8_of_canRead1 _ _ (fun p hp =>
      ha.2.readPerm _ (Or.inl (addr_within_sub he.tableFit (fitBucket he lt) hp)))
  let s9 := (put s8 17 (addr (u64At m (bucket a i)))).advancePC
  have eval8 : e.prog.evalInst indexed s8 = s9 := by
    rw [indexedStep _ _ perm,loc,H8.mem,uintRead e ha]
  have step8 : Fragment e s8 s9 (readLog e 8 (bucket a i)) :=
    one (s := s8) (i := ⟨8,by decide⟩) ha.1 (H8.mem.symm ▸ ha.2.loaded) H8.running H8.pc
      rfl rfl eval8 (Event.mk.injEq .. |>.mpr ⟨H8.pc,H8.sp,(indexedAccess s8).trans
        (congrArg (fun p => [DataAccess.mk false p 8]) loc),rfl⟩)
  have H9 : Ready e a 9 s9 := by
    refine ⟨advancePcAt (s := put s8 17 _) H8.pc,H8.running,H8.mem,H8.sp,H8.fp,?_,?_,?_⟩
    · simp (config := {decide := true}) only [s9,getNext,getPutOther,H8.right]
    · simp (config := {decide := true}) only [s9,getNext,getPutOther,H8.out]
    · intro l lo up
      simp only [s9,getNext,getPutOther _ _ _ _ (apartReg lo up (by decide : 17 = 0 ∨ 9 ≤ 17 ∧ 17 < 18)),H8.saved l lo up]
  have step9 : Fragment e s9 (e.prog.evalInst (.cbz .W64 false (r 17) 100) s9) (quiet e 9) :=
    one (s := s9) (i := ⟨9,by decide⟩) ha.1 (H9.mem.symm ▸ ha.2.loaded) H9.running H9.pc
      rfl rfl rfl (Event.mk.injEq .. |>.mpr ⟨H9.pc,H9.sp,rfl,rfl⟩)
  have branch : e.prog.evalInst (.cbz .W64 false (r 17) 100) s9 =
      if stored m a i = 0 then s9.setPC (s9.pc+100) else s9.advancePC := by
    change (if (get s9 17 == 0#64) then _ else _) = _
    have raw : get s9 17 = addr (stored m a i) := by simp (config := {decide := true}) only [s9, getPc, getPS, getNext, getPutSame, getPutOther, stored]
    simp only [raw,beq_iff_eq,← BitVec.toNat_inj,stored,word]
    <;> rfl
  rw [branch] at step9
  rw [more,scan]
  by_cases nz : stored m a i = 0
  · rw [ite_eq_left nz] at step9
    simp only [ite_eq_left nz]
    obtain ⟨f,walk,post⟩ := miss he ha _ (H9.jump 100 (j := 34) (by decide))
    exact ⟨f,step8 _ _ (step9 _ _ walk),post⟩
  rw [ite_eq_right nz] at step9
  simp only [ite_eq_right nz]
  let s10 := s9.advancePC
  have H10 := H9.follow
  obtain ⟨f,walk,post⟩ := inspect0 he ha i n _ _ lt nz (advance he ha i n lt bound next) _ H10
      (by simp (config := {decide := true}) only [s10, s9, getPc, getPS, getNext, getPutSame, getPutOther, cnt] <;> rfl)
      (by simp (config := {decide := true}) only [s10, s9, getPc, getPS, getNext, getPutSame, getPutOther, ix] <;> rfl)
      (by simp (config := {decide := true}) only [s10, s9, getPc, getPS, getNext, getPutSame, getPutOther, left] <;> rfl)
      (by simp (config := {decide := true}) only [s10, s9, getPc, getPS, getNext, getPutSame, getPutOther, roots] <;> rfl)
      (by simp (config := {decide := true}) only [s10, s9, getPc, getPS, getNext, getPutSame, getPutOther, slots] <;> rfl)
      (by simp (config := {decide := true}) only [s10, s9, getPc, getPS, getNext, getPutSame, getPutOther, stored])
  exact ⟨f,step8 _ _ (step9 _ _ (walk)),post⟩

private theorem loop {e : Env} {m : Lantern.Reference.Memory} {a : Args}
    (he : Entry m a) (ha : admitted e m a) (n i : Nat) (lt : i < a.count)
    (bound : n+1 ≤ a.count) : Chain e m a i n := by
  induction n generalizing i with
  | zero => exact probe he ha i 0 lt bound (by intro j h;omega)
  | succ k ih =>
    refine probe he ha i _ lt bound ?_
    intro j hj
    cases hj
    exact ih _ (Nat.mod_lt _ he.positive) (by omega)

theorem execution (e : Env) (m : Lantern.Reference.Memory) (a : Args)
    (he : Entry m a) (ha : admitted e m a) :
    Runs e m a e.state (ref m a) (footprint e m a) := by
  let s0 := e.state
  have H0 : Ready e a 0 s0 :=
    ⟨by simpa [s0,pcAt,ha.1.offset] using ha.2.pc,ha.2.running,rfl,rfl,rfl,
      ha.2.argRegs 1 (by simp [argsList]),ha.2.argRegs 2 (by simp [argsList]),fun _ _ _ => rfl⟩
  have base : get s0 0 = addr a.table := ha.2.argRegs 0 (by simp [argsList])
  let s1 := (put s0 12 (addr (u64At m (a.table+40)))).advancePC
  obtain ⟨step0,H1⟩ := readStep ha (s := s0) H0 12 0 40 (a.table+40)
    (by decide) (by decide) rfl (by simp (config := {decide := true}) only [getPc, getPS, getNext, getPutSame, getPutOther, base, ← BitVec.ofNat_add]) (fun _ hj => Or.inl (addr_within_sub he.tableFit (show 40+8 ≤ a.extent by have := he.headerFit;omega) hj))
  let s2 := (put s1 12 (addr (a.table+a.roots))).advancePC
  have eval1 : e.prog.evalInst (regOp .ADD (r 12) (r 0) (r 12)) s1 = s2 := by
    rw [addRegStep]
    simp (config := {decide := true}) only [s1, getPc, getPS, getNext, getPutSame, getPutOther, s2, base, he.rootsEq, ← BitVec.ofNat_add]
    <;> rfl
  obtain ⟨step1,H2⟩ := logicalStep ha (s := s1) H1 12 (addr (a.table+a.roots))
    (by decide) (by decide) (regOp .ADD (r 12) (r 0) (r 12)) rfl eval1 (Event.mk.injEq .. |>.mpr ⟨H1.pc,H1.sp,rfl,rfl⟩) rfl rfl
  let s3 := (put s2 11 (addr (u64At m (a.table+48)))).advancePC
  obtain ⟨step2,H3⟩ := readStep ha (s := s2) H2 11 0 48 (a.table+48)
    (by decide) (by decide) rfl (by simp (config := {decide := true}) only [s2, s1, getPc, getPS, getNext, getPutSame, getPutOther, base, ← BitVec.ofNat_add]) (fun _ hj => Or.inl (addr_within_sub he.tableFit (show 48+8 ≤ a.extent by have := he.headerFit;omega) hj))
  let s4 := (put s3 9 (addr a.count - 1)).advancePC
  have eval3 : e.prog.evalInst (immOp .SUB 9 11 1) s3 = s4 := by
    rw [subTo9]
    simp (config := {decide := true}) only [s3, s2, s1, getPc, getPS, getNext, getPutSame, getPutOther, s4, he.countEq]
    <;> rfl
  obtain ⟨step3,H4⟩ := logicalStep ha (s := s3) H3 9 (addr a.count - 1)
    (by decide) (by decide) (immOp .SUB 9 11 1) rfl eval3 (Event.mk.injEq .. |>.mpr ⟨H3.pc,H3.sp,rfl,rfl⟩) rfl rfl
  let s5 := (put s4 16 (addr (u64At m (a.table+24)))).advancePC
  obtain ⟨step4,H5⟩ := readStep ha (s := s4) H4 16 0 24 (a.table+24)
    (by decide) (by decide) rfl (by simp (config := {decide := true}) only [s4, s3, s2, s1, getPc, getPS, getNext, getPutSame, getPutOther, base, ← BitVec.ofNat_add]) (fun _ hj => Or.inl (addr_within_sub he.tableFit (show 24+8 ≤ a.extent by have := he.headerFit;omega) hj))
  let s6 := (put s5 16 (addr (a.table+a.slots))).advancePC
  have eval5 : e.prog.evalInst (regOp .ADD (r 16) (r 0) (r 16)) s5 = s6 := by
    rw [addRegStep]
    simp (config := {decide := true}) only [s5, s4, s3, s2, s1, getPc, getPS, getNext, getPutSame, getPutOther, s6, base, he.slotsEq, ← BitVec.ofNat_add]
    <;> rfl
  obtain ⟨step5,H6⟩ := logicalStep ha (s := s5) H5 16 (addr (a.table+a.slots))
    (by decide) (by decide) (regOp .ADD (r 16) (r 0) (r 16)) rfl eval5 (Event.mk.injEq .. |>.mpr ⟨H5.pc,H5.sp,rfl,rfl⟩) rfl rfl
  let s7 := (put s6 10 (addr (u64At m (a.query+0)))).advancePC
  obtain ⟨step6,H7⟩ := readStep ha (s := s6) H6 10 1 0 (a.query+0)
    (by decide) (by decide) rfl (by rw [H6.right,← BitVec.ofNat_add]) (fun _ hj => Or.inr (addr_within_sub he.queryFit (by decide : 0+8 ≤ 32) hj))
  let s8 := (put s7 10 (addr (start m a))).advancePC
  have eval7 : e.prog.evalInst (masked) s7 = s8 := by
    rw [maskedStep]
    simp (config := {decide := true}) only [s7, s6, s5, s4, s3, s2, s1, getPc, getPS, getNext, getPutSame, getPutOther, s8, he.mask, Nat.add_zero, start]
    <;> rfl
  obtain ⟨step7,H8⟩ := logicalStep ha (s := s7) H7 10 (addr (start m a))
    (by decide) (by decide) (masked) rfl eval7 (Event.mk.injEq .. |>.mpr ⟨H7.pc,H7.sp,rfl,rfl⟩) rfl rfl
  rw [ref_eq _ _ he,footprint]
  have positive := he.positive
  obtain ⟨j,hj⟩ : ∃ j, a.count = j+1 := ⟨a.count-1,by omega⟩
  rw [hj]
  obtain ⟨f,walk,post⟩ := loop he ha j (start m a) (Nat.mod_lt _ positive) (by omega) _ H8
      (by simp (config := {decide := true}) only [s8, s7, s6, s5, s4, s3, s2, s1, getPc, getPS, getNext, getPutSame, getPutOther, he.countEq,hj] <;> rfl)
      (by simp (config := {decide := true}) only [s8, s7, s6, s5, s4, s3, s2, s1, getPc, getPS, getNext, getPutSame, getPutOther, he.countEq,hj] <;> rfl)
      (by simp (config := {decide := true}) only [s8, s7, s6, s5, s4, s3, s2, s1, getPc, getPS, getNext, getPutSame, getPutOther, he.countEq,hj] <;> rfl)
      (by simp (config := {decide := true}) only [s8, s7, s6, s5, s4, s3, s2, s1, getPc, getPS, getNext, getPutSame, getPutOther, he.countEq,hj] <;> rfl)
      (by simp (config := {decide := true}) only [s8, s7, s6, s5, s4, s3, s2, s1, getPc, getPS, getNext, getPutSame, getPutOther, he.countEq,hj] <;> rfl)
  exact ⟨f,step0 _ _ (step1 _ _ (step2 _ _ (step3 _ _ (step4 _ _ (step5 _ _ (step6 _ _ (step7 _ _ (walk)))))))),post⟩

structure Safe (e : Env) (a : Args) (l : List Event) (fuel : Nat) : Prop where
  sp : ∀ ev ∈ l, ev.low = e.state.sp
  silent : calls e l = []
  accesses : ∀ x ∈ l.flatMap Event.accesses,
    x = ⟨true, addr a.out, 8⟩ ∨ (∃ d, d+8 ≤ a.extent ∧ x = ⟨false,addr (a.table+d),8⟩) ∨
      ∃ d, d+8 ≤ 32 ∧ x = ⟨false,addr (a.query+d),8⟩
  steps : l.length ≤ fuel

private theorem Safe.add {e : Env} {a : Args} {l : List Event} {fuel : Nat}
    (h : Safe e a l fuel) (i : Nat) (xs : List DataAccess)
    (ok : ∀ x ∈ xs, x = ⟨true, addr a.out, 8⟩ ∨ (∃ d, d+8 ≤ a.extent ∧ x = ⟨false,addr (a.table+d),8⟩) ∨
      ∃ d, d+8 ≤ 32 ∧ x = ⟨false,addr (a.query+d),8⟩) :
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


private theorem Safe.query {e : Env} {a : Args} {l : List Event} {fuel : Nat}
    (h : Safe e a l fuel) (i d : Nat) (ok : d+8 ≤ 32) :
    Safe e a (readLog e i (a.query+d) :: l) (fuel+1) :=
  h.add i _ (fun _ hx => Or.inr (Or.inr ⟨d,ok,List.mem_singleton.mp hx⟩))

private theorem Safe.row {e : Env} {a : Args} {l : List Event} {fuel : Nat}
    (h : Safe e a l fuel) (i d : Nat) (ok : d+8 ≤ a.extent) :
    Safe e a (readLog e i (a.table+d) :: l) (fuel+1) :=
  h.add i _ (fun _ hx => Or.inr (Or.inl ⟨d,ok,List.mem_singleton.mp hx⟩))

private theorem safeFinish (e : Env) (a : Args) :
    Safe e a (finishLog e a) 3 := by
  have nil : Safe e a [] 0 := ⟨by simp,rfl,by simp,by simp⟩
  have tail := (nil.skip 37).skip 36
  exact tail.add 35 [⟨true,addr a.out,8⟩] (by simp)


private theorem Safe.raise {e : Env} {a : Args} {l : List Event} {u v : Nat}
    (h : Safe e a l u) (le : u ≤ v) : Safe e a l v :=
  ⟨h.sp,h.silent,h.accesses,Nat.le_trans h.steps le⟩

private theorem safe (e : Env) (m : Lantern.Reference.Memory) (a : Args)
    (he : Entry m a) (n i : Nat) (fit : 0 < n → i < a.count) : Safe e a (scan e m a i n) (26*n+4) := by
  have miss := (safeFinish e a).skip 34
  induction n generalizing i with
  | zero => rw [scan]; exact miss
  | succ n ih =>
    have lt := fit (by omega)
    have next := ih ((i+1)%a.count) (fun _ => Nat.mod_lt _ (by omega))
    rw [scan]
    unfold bucket
    rw [Nat.add_assoc a.table]
    by_cases nz : stored m a i = 0
    · rw [ite_eq_left nz]
      exact ((miss.skip 9).row 8 _ (fitBucket he lt)).raise (by omega)
    rw [ite_eq_right nz]
    have fit := fitRow he lt nz
    have tail : Safe e a (scanAdvance e a n (scan e m a ((i+1)%a.count) n)) (26*n+9) := by
      unfold scanAdvance
      split
      · exact ((miss.skip 30).skip 29).raise (by omega)
      · exact (((((next.skip 33).skip 32).skip 31).skip 30).skip 29)
    have ok3 : Safe e a (scanTest3 e m a i
        (scanAdvance e a n (scan e m a ((i+1)%a.count) n))) (26*n+13) := by
      unfold scanTest3
      rw [show rowBase m a i+24 = a.table + (a.slots+index m a i*104+24) by simp only [rowBase,slot,Nat.add_assoc]]
      split
      · exact (((((safeFinish e a).skip 28).skip 27).query 26 24 (by decide)).row 25 (a.slots+index m a i*104+24) (by omega)).raise (by omega)
      · exact ((((tail.skip 28).skip 27).query 26 24 (by decide)).row 25 (a.slots+index m a i*104+24) (by omega)).raise (by omega)
    have ok2 : Safe e a (scanTest2 e m a i
        (scanAdvance e a n (scan e m a ((i+1)%a.count) n))) (26*n+17) := by
      unfold scanTest2
      rw [show rowBase m a i+16 = a.table + (a.slots+index m a i*104+16) by simp only [rowBase,slot,Nat.add_assoc]]
      split
      · exact ((((ok3.skip 24).skip 23).query 22 16 (by decide)).row 21 (a.slots+index m a i*104+16) (by omega)).raise (by omega)
      · exact ((((tail.skip 24).skip 23).query 22 16 (by decide)).row 21 (a.slots+index m a i*104+16) (by omega)).raise (by omega)
    have ok1 : Safe e a (scanTest1 e m a i
        (scanAdvance e a n (scan e m a ((i+1)%a.count) n))) (26*n+21) := by
      unfold scanTest1
      rw [show rowBase m a i+8 = a.table + (a.slots+index m a i*104+8) by simp only [rowBase,slot,Nat.add_assoc]]
      split
      · exact ((((ok2.skip 20).skip 19).query 18 8 (by decide)).row 17 (a.slots+index m a i*104+8) (by omega)).raise (by omega)
      · exact ((((tail.skip 20).skip 19).query 18 8 (by decide)).row 17 (a.slots+index m a i*104+8) (by omega)).raise (by omega)
    have ok0 : Safe e a (scanTest0 e m a i
        (scanAdvance e a n (scan e m a ((i+1)%a.count) n))) (26*n+28) := by
      unfold scanTest0
      rw [show rowBase m a i+0 = a.table + (a.slots+index m a i*104+0) by simp only [rowBase,slot,Nat.add_assoc]]
      split
      · exact (((((((ok1.skip 16).skip 15).query 14 0 (by decide)).row 13 (a.slots+index m a i*104+0) (by omega)).skip 12).skip 11).skip 10).raise (by omega)
      · exact (((((((tail.skip 16).skip 15).query 14 0 (by decide)).row 13 (a.slots+index m a i*104+0) (by omega)).skip 12).skip 11).skip 10).raise (by omega)
    exact ((ok0.skip 9).row 8 _ (fitBucket he lt)).raise (by omega)

theorem safety (e : Env) (m : Lantern.Reference.Memory) (a : Args) (he : Entry m a) :
    Safe e a (footprint e m a) (stepBound m a) := by
  have := he.headerFit
  have h := safe e m a he a.count (start m a) (fun lt => Nat.mod_lt _ lt)
  exact (((((((h.skip 7).query 6 0 (by decide)).skip 5).row 4 24 (by omega)).skip 3).row 2 48 (by omega)).skip 1).row 0 40 (by omega)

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
  · exact Or.inl (addr_within_sub he.tableFit hd (List.mem_range.mp hj))
  · exact Or.inr (addr_within_sub he.queryFit hd (List.mem_range.mp hj))

theorem equal : spec.Equal .arm64 stepBound machine := by
  intro e m a he ha
  have hs := safety e m a he
  have runOK := execution e m a he ha
  generalize footprint e m a = l at hs runOK
  obtain ⟨t,walk,retOk,status,out,frame,_⟩ := runOK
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


theorem sameLogAt {e₁ e₂ : Env} {m₁ m₂ : Lantern.Reference.Memory} {a : Args}
    (he : Entry m₁ a) (baseEq : e₁.base = e₂.base) (spEq : e₁.state.sp = e₂.state.sp)
    (hm : ∀ p, contract.readable m₁ a p → ¬contract.secret m₁ a p → m₁ p = m₂ p) :
    footprint e₁ m₁ a = footprint e₂ m₂ a := by

  have hq (d : Nat) (hd : d+8 ≤ 32) :
      u64At m₁ (a.query+d) = u64At m₂ (a.query+d) := by
    apply GetMaxPayloadGasLimit.u64At_congr
    intro j hj
    apply hm _ _ (fun h => h)
    rw [show addr (a.query+d+j) = addr (a.query+d) + addr j from BitVec.ofNat_add ..]
    exact Or.inr (addr_within_sub he.queryFit hd hj)
  have hd (d : Nat) (hd : d+8 ≤ a.extent) :
      u64At m₁ (a.table+d) = u64At m₂ (a.table+d) := by
    apply GetMaxPayloadGasLimit.u64At_congr
    intro j hj
    apply hm _ _ (fun h => h)
    rw [show addr (a.table+d+j) = addr (a.table+d) + addr j from BitVec.ofNat_add ..]
    exact Or.inl (addr_within_sub he.tableFit hd hj)
  have startEq : start m₁ a = start m₂ a := by
    unfold start
    have eq := hq 0 (by decide)
    rw [Nat.add_zero] at eq
    rw [eq]
  have aux (n i : Nat) (lt : i < a.count) :
      scan e₁ m₁ a i n = scan e₂ m₂ a i n := by
    induction n generalizing i with
    | zero => simp only [scan,readLog,quiet,finishLog,pcAt,baseEq,spEq]
    | succ n ih =>
      have same := ih ((i+1)%a.count) (Nat.mod_lt _ he.positive)
      have hb : stored m₁ a i = stored m₂ a i := by
        unfold stored bucket
        rw [Nat.add_assoc]
        exact hd _ (fitBucket he lt)
      rw [scan,scan,← hb]
      by_cases nz : stored m₁ a i = 0
      · simp only [ite_eq_left nz,readLog,quiet,finishLog,pcAt,baseEq,spEq]
      have hr : rowBase m₂ a i = rowBase m₁ a i := by rw [rowBase,rowBase,index,index,hb]
      have ht (j : Nat) (hj : j+8 ≤ 32) :
          u64At m₁ (rowBase m₁ a i+j) = u64At m₂ (rowBase m₁ a i+j) := by
        have := fitRow he lt nz
        unfold rowBase slot
        simp only [Nat.add_assoc]
        exact hd _ (by omega)
      simp only [ite_eq_right nz,scanTest0,scanTest1,scanTest2,scanTest3,scanAdvance,readLog,quiet,finishLog,pcAt,baseEq,spEq,same,hr,
        hq 0 (by decide),hq 8 (by decide),hq 16 (by decide),hq 24 (by decide),
        ht 0 (by decide),ht 8 (by decide),ht 16 (by decide),ht 24 (by decide)]
  have all := aux a.count (start m₁ a) (Nat.mod_lt _ he.positive)
  rw [startEq] at all
  simp only [footprint,startEq,all,readLog,quiet,finishLog,pcAt,baseEq,spEq]


theorem sameLog {e₁ e₂ : Env} {m₁ m₂ : Lantern.Reference.Memory} {a : Args}
    (he : Entry m₁ a) (hp : SamePublic e₁ e₂)
    (hm : ∀ p, contract.readable m₁ a p → ¬contract.secret m₁ a p → m₁ p = m₂ p) :
    footprint e₁ m₁ a = footprint e₂ m₂ a :=
  sameLogAt he hp.1 hp.2.2.2.2.2.1 hm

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

abbrev ControlTrace := Lantern.Reference.DbFind.ControlTrace machine controlExecution

theorem controlTrace : ControlTrace := by
  intro e₁ e₂ m₁ m₂ a f₁ f₂ pcs₁ pcs₂ he₁ he₂ ha₁ ha₂ hp hm ex₁ ex₂
  obtain ⟨_, hw₁, _⟩ := execution e₁ m₁ a he₁ ha₁
  obtain ⟨_, hw₂, _⟩ := execution e₂ m₂ a he₂ ha₂
  obtain ⟨t₁, hx₁, rfl⟩ := ex₁
  obtain ⟨t₂, hx₂, rfl⟩ := ex₂
  rw [(DWalk.unique hx₁ hw₁).2, (DWalk.unique hx₂ hw₂).2]
  exact congrArg (List.map Event.pc) (sameLog he₁ hp hm)

private def sampleArgs : Args := ⟨.mainnet, 0x2000038, 0x2010000, 0x2100000, 1, 72, 64, 0, 64⟩
private def sampleBase : Lantern.Reference.Address := 0x37b040
private def sampleProg : Program := .ofWords sampleBase (words).toList
private def sampleData (q : Lantern.Reference.Address) : BitVec 8 :=
  if q = 0x2000050 ∨ q = 0x2000060 then 64 else if q = 0x2000068 then 1 else 0
private def sampleMem : Arm64.Memory := {
  cells := fun p => if sampleBase.toNat ≤ p.toNat ∧ p.toNat < sampleBase.toNat + 152 then
    some (some Perm.rx, (sampleProg).code[(p - sampleBase).toNat]!)
    else some (some Perm.rw, sampleData p)
}
private def sampleEnv : Env := {
  state := {
    pc := sampleBase
    sp := 0x3000000
    regs := ((RegFile.empty.write 0 (addr sampleArgs.table)).write 1 (addr sampleArgs.query)).write 2 (addr sampleArgs.out)
    mem := (sampleMem)
    status := .Running
  }
  prog := (sampleProg)
  base := sampleBase
  textBytes := 152
  calleeName := fun _ => ""
  mkEvent := event
  stackBytes := 0
  entryOffset := 0
}

private theorem sampleLoaded : (sampleProg).CodeLoaded (sampleMem) := by
  unfold Program.CodeLoaded
  refine ⟨by decide, by decide, ?_⟩
  intro i hi
  change i < 152 at hi
  have hp : (sampleBase + addr i).toNat = 0x37b040 + i := by
    rw [BitVec.toNat_add, BitVec.toNat_ofNat, show sampleBase.toNat = 0x37b040 from rfl,
      Nat.mod_eq_of_lt (by omega : i < 2 ^ 64), Nat.mod_eq_of_lt (by omega)]
  have hi' : (sampleBase + addr i - sampleBase).toNat = i := by
    rw [show sampleBase + addr i - sampleBase = addr i by bv_omega]
    rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]
  have hc : (sampleMem).cells (sampleBase + addr i) = some (some Perm.rx, (sampleProg).code[i]) := by
    simp only [sampleMem, hp, show sampleBase.toNat = 0x37b040 from rfl, hi']
    rw [ite_eq_left (by omega : 0x37b040 ≤ 0x37b040 + i ∧ 0x37b040 + i < 0x37b040 + 152),
      getElem!_pos (sampleProg).code i hi]
  change (sampleMem).read8 (sampleBase + addr i) = _ ∧ (sampleMem).perm (sampleBase + addr i) = some Perm.rx ∧
    (sampleMem).isLazyFree (sampleBase + addr i) = false
  simp [Arm64.Memory.read8, Arm64.Memory.perm, Arm64.Memory.isLazyFree, hc] <;> exact ⟨rfl, rfl⟩

private theorem samplePerm (q : Lantern.Reference.Address) (hq : 0x37b040 + 152 ≤ q.toNat) :
    (sampleMem).canRead q 1 = true ∧ (sampleMem).canWrite q 1 = true := by
  have hc : (sampleMem).cells q = some (some Perm.rw, sampleData q) := by
    change (if 0x37b040 ≤ q.toNat ∧ q.toNat < 0x37b040 + 152 then _ else _) = _
    rw [ite_eq_right (by omega : ¬(0x37b040 ≤ q.toNat ∧ q.toNat < 0x37b040 + 152))]
  simp only [Arm64.Memory.canRead, Arm64.Memory.canWrite, Arm64.Memory.allPerm, Arm64.Memory.allNoLazyFree,
    Arm64.Memory.perm, Arm64.Memory.isLazyFree, hc]
  exact ⟨rfl, rfl⟩

theorem nonVacuity : ∃ e m a, contract.entry m a ∧ (machine).admissible e m a := by
  refine ⟨(sampleEnv), (sampleMem).read8, sampleArgs, ?_, ?_⟩
  · change Entry (sampleMem).read8 sampleArgs
    constructor
    all_goals first | (unfold Fits; decide) | (unfold Apart; decide) | (decide +kernel) | exact ⟨0,rfl⟩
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
      change 0x37b040 ≤ q.toNat ∧ q.toNat < 0x37b040 + 152 at h
      omega
    · intro q hq
      change 0x3000000 - 0 ≤ q.toNat ∧ q.toNat < 0x3000000 at hq
      omega
    · intro q hq
      change (0x2000038 ≤ q.toNat ∧ q.toNat < 0x2000038 + 72) ∨
        (0x2010000 ≤ q.toNat ∧ q.toNat < 0x2010000 + 32) at hq
      exact ((samplePerm) q (by omega)).1
    · intro q hq
      change 0x2100000 ≤ q.toNat ∧ q.toNat < 0x2100000 + 8 at hq
      exact (samplePerm) q (by omega)


end Lantern.ARM64.DbFind
