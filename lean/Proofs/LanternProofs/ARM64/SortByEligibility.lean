import LanternProofs.ARM64.lantern_seen_size.TailOps
import LanternProofs.SortByEligibility
import LanternModels.ARM64.lantern_sort_by_eligibilityImage
import LanternProofs.ARM64.lantern_app_store_slot.Loop

namespace Lantern.ARM64.SortByEligibility

open Arm64 Lantern.Contract Lantern.Models Lantern.Models.ARM64
open Lantern.Reference Lantern.Reference.SortByEligibility
open Lantern.Proofs.ARM64.Contract Lantern.Proofs.ARM64.Helpers Lantern.Proofs.ARM64.Helpers.Mem
open Lantern.Proofs.ARM64.lantern_app_store_slot
  (r get put load movZ regOp retInst event loadStep movZStep immOp subResult cmpStep subC subZ addRegStep subRegStep retStep
    getPutSame getPutOther getNext getPc pcAt advancePcAt pcForward)

set_option linter.unusedSimpArgs false
set_option maxHeartbeats 600000
set_option maxRecDepth 16000

private abbrev contract := spec


abbrev stepBound (_ : Lantern.Reference.Memory) (a : Args) : Nat := budget a

abbrev words := lantern_sort_by_eligibility.words0


private abbrev field (dst base : Nat) (off : BitVec 64) : Instr :=
  .ldr .W64 .X64 false (r dst) (.Offset (r base) off)

private abbrev cmpImm (d : Nat) (x : BitVec 12) : Instr :=
  .addSubImm .W64 .SUBS .xzr (r d) x false

open Lantern.Proofs.ARM64.lantern_seen_size (lsr lsl lsrStep lslStep)

private abbrev loadIdx (d x : Nat) : Instr :=
  .ldr .W64 .X64 false (r d) (.RegOffset (r 0) (r x) .UXTX 3)
private abbrev storeBase (d : Nat) : Instr := .str .X64 (r d) (.Offset (r 0) 0)
private abbrev storeIdx (d x : Nat) : Instr := .str .X64 (r d) (.RegOffset (r 0) (r x) .UXTX 3)
private abbrev cmpRegOp (x y : Nat) := regOp .SUBS .xzr (r x) (r y)
private abbrev pick (d x : Nat) : Instr := .condSelect .W64 .CSEL (r d) (r x) (r d) .HI
private abbrev copyReg (dst src : Nat) : Instr := .logicalShift .W64 .ORR (r dst) .xzr (r src) .LSL 0

private abbrev offsetV (d x : Nat) : Instr := .addSubShift .W64 .ADD (r d) (r 2) (r x) .LSL 7

def instrs : Array Instr :=
  #[field 1 1 0,lsr 9 1 1,.cbz .W64 false (r 9) 16,immOp .SUB 9 9 1,
    copyReg 3 9,.b 36,cmpImm 1 2,.bCond .CC 156,
    immOp .SUB 1 1 1,field 5 0 0,loadIdx 6 1,storeBase 6,
    storeIdx 5 1,movZ 3 0,lsl 5 3 1,immOp .ADD 5 5 1,
    cmpRegOp 5 1,.bCond .CS 112,loadIdx 7 5,immOp .ADD 6 5 1,
    cmpRegOp 6 1,.bCond .CS 44,loadIdx 8 6,offsetV 14 8,
    field 14 14 96,offsetV 15 7,field 15 15 96,cmpRegOp 14 15,
    .bCond .NE 8,cmpRegOp 8 7,pick 5 6,pick 7 8,
    loadIdx 8 3,offsetV 14 8,field 14 14 96,offsetV 15 7,
    field 15 15 96,cmpRegOp 14 15,.bCond .NE 8,cmpRegOp 8 7,
    .bCond .CS 20,storeIdx 7 3,storeIdx 8 5,copyReg 3 5,
    .b (-120),.b (-172),movZ 0 0,retInst]

theorem decoded (i : Fin 48) : decode (words)[i.val]! = some (instrs)[i.val]! := by decide +revert

def program (e : Env) : Program := .ofWords e.base (words).toList

structure Image (e : Env) : Prop where
  offset : e.entryOffset = 0
  size : e.textBytes = 192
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
    (placed : e.prog.CodeLoaded s.mem) {i : Fin 48} (pc : s.pc = pcAt e i.val) :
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

private theorem codeAfterStore {e : Env} (h : Image e) {mem : Arm64.Memory} {out : Nat}
    (hf : Fits out 8) (v : BitVec 64) (apart : ∀ p, Within out 8 p → ¬image e p)
    (hc : e.prog.CodeLoaded mem) : e.prog.CodeLoaded (mem.write64 (addr out) v) := by
  rw [Program.CodeLoaded] at hc ⊢
  obtain ⟨hal, hfit, hcells⟩ := hc
  refine ⟨hal, hfit, fun i hi => ?_⟩
  obtain ⟨hread, hp, hl⟩ := hcells i hi
  have hsize : e.prog.code.length = 192 := by
    rw [h.prog, program, ofWords_code_length]
    decide
  have hbase : e.prog.base = e.base := by rw [h.prog, program]; rfl
  have hout : ¬Within out 8 (e.prog.base + addr i) := fun hw => by
    apply apart _ hw
    rw [hbase, hsize] at hfit
    have hi' : i < 192 := hsize ▸ hi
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

private theorem one {e : Env} {s t : State} {ev : Event} {i : Fin 48}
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


private theorem apartReg {k j : Nat} (lo : 18 ≤ k) (hi : k ≤ 30) (small : j < 18) :
    BitVec.ofNat 5 k ≠ BitVec.ofNat 5 j := by
  intro heq
  have h := congrArg BitVec.toNat heq
  simp only [BitVec.toNat_ofNat] at h
  omega

def quiet (e : Env) (i : Nat) : Event := ⟨pcAt e i, e.state.sp, [], none⟩


private theorem condCC (x y : BitVec 64) :
    ConditionHolds .CC (AddWithCarry64 x (~~~y) true).2 = decide (x < y) := by
  change (!(AddWithCarry64 x (~~~y) true).2.c) = _
  rw [subC]
  apply Bool.eq_iff_iff.mpr
  simp only [Bool.not_eq_true', decide_eq_false_iff_not, decide_eq_true_eq, BitVec.lt_def, Nat.not_le]

private theorem condLS (x y : BitVec 64) :
    ConditionHolds .LS (AddWithCarry64 x (~~~y) true).2 = decide (x.toNat ≤ y.toNat) := by
  simp only [ConditionHolds, subC, subZ]
  apply Bool.eq_iff_iff.mpr
  simp only [Bool.or_eq_true,Bool.not_eq_true',Bool.and_eq_false_iff, Bool.not_eq_false',
    decide_eq_false_iff_not,decide_eq_true_eq, beq_iff_eq]
  bv_omega


private theorem condHI (x y : BitVec 64) :
    ConditionHolds .HI (AddWithCarry64 x (~~~y) true).2 = decide (y.toNat < x.toNat) := by
  have neg := congrArg Bool.not (condLS x y)
  simp only [ConditionHolds,Bool.not_not] at neg
  rw [ConditionHolds,neg]
  by_cases h : x.toNat ≤ y.toNat
  · simp [h,Nat.not_lt.mpr h]
  · simp [h,Nat.lt_of_not_ge h]

theorem zeroBranch (p : Program) (s : State) (nz : Bool) (reg : Nat) (disp : BitVec 64)
    (take : Bool) (hc : ((s.readReg64 (r reg) != 0) == nz) = take) :
    p.evalInst (.cbz .W64 nz (r reg) disp) s =
      s.setPC (if take then s.pc + disp else s.pc + 4) := by
  cases take <;> cases nz <;> simp_all [Program.evalInst, execInstWithSvc,
    State.readReg, State.advancePC, State.setPC, beq_iff_eq, bne_iff_ne]

theorem condBranch (p : Program) (s : State) (cc : CondCode) (disp : BitVec 64)
    (take : Bool) (hc : ConditionHolds cc s.pstate = take) :
    p.evalInst (.bCond cc disp) s = s.setPC (if take then s.pc + disp else s.pc + 4) := by
  cases take <;> simp [put,State.writeReg,Program.evalInst, execInstWithSvc, State.advancePC, State.setPC, hc]



private theorem cmpIStep (p : Program) (s : State) (d : Nat) (v : BitVec 12) :
    p.evalInst (cmpImm d v) s =
    (s.setPState (AddWithCarry64 (get s d) (~~~(v.zeroExtend 64)) true).2).advancePC := by
  simp [Program.evalInst,execInstWithSvc,evalAddSub,State.readReg,State.writeReg,State.writeReg64]
  <;> rfl

private theorem incStep (p : Program) (s : State) (d x : Nat) (v : BitVec 12) :
    p.evalInst (immOp .ADD d x v) s =
    (put s d (get s x + v.zeroExtend 64)).advancePC := by
  simp [Program.evalInst,execInstWithSvc,evalAddSub,State.writeReg,State.readReg,addWithCarry64_false_res]
  <;> rfl

private theorem condCS (x y : BitVec 64) :
    ConditionHolds .CS (AddWithCarry64 x (~~~y) true).2 = decide (y.toNat ≤ x.toNat) := by
  change (AddWithCarry64 x (~~~y) true).2.c = _
  rw [subC]

private theorem copyStep (p : Program) (s : State) (dst src : Nat) :
    p.evalInst (copyReg dst src) s = (put s dst (get s src)).advancePC := by
  simp [Program.evalInst,copyReg,execInstWithSvc,shiftVal,shift64,evalLogical,show s.readReg64 .xzr = 0#64 from rfl,State.readReg,State.writeReg]
  <;> rfl


private theorem decr (p : Program) (s : State) (d : Nat) :
    p.evalInst (immOp .SUB d d 1) s = (put s d (get s d - 1)).advancePC := by
  simp [Program.evalInst,execInstWithSvc,evalAddSub,State.writeReg,State.readReg,subResult]
  exact congrArg (fun w => (put s d w).advancePC) (subResult (get s d) 1)

private theorem pickStep (p : Program) (s : State) (d x : Nat) :
    p.evalInst (pick d x) s =
      (put s d (if ConditionHolds .HI s.pstate then get s x else get s d)).advancePC := by
  simp [Program.evalInst,execInstWithSvc,State.readReg,State.writeReg]
  <;> rfl

private theorem loadIdxStep (p : Program) (s : State) (d x : Nat)
    (hr : s.mem.canRead (get s 0 + (get s x <<< (3 : Nat))) 8 = true) :
    p.evalInst (loadIdx d x) s =
    (put s d (s.mem.read64 (get s 0 + (get s x <<< (3 : Nat))))).advancePC := by
  change s.mem.canRead (s.readReg64 (.gpr 0#5) + (s.readReg64 (.gpr (BitVec.ofNat 5 x)) <<< (3 : Nat))) 8 = true at hr
  simp [Program.evalInst,execInstWithSvc,execLdr,checkAddrSPAligned,checkRegSPAligned,
    evalAddrMode,AddrMode.baseReg,MemWidth.bytes,Memory.readSized,argReg,extendVal,hr]
  <;> rfl

private theorem storeIdxStep (p : Program) (s : State) (d x : Nat)
    (hr : s.mem.canWrite (get s 0 + (get s x <<< (3 : Nat))) 8 = true) :
    p.evalInst (storeIdx d x) s =
    (s.setMem (s.mem.write64 (get s 0 + (get s x <<< (3 : Nat))) (get s d))).advancePC := by
  change s.mem.canWrite (s.readReg64 (.gpr 0#5) + (s.readReg64 (.gpr (BitVec.ofNat 5 x)) <<< (3 : Nat))) 8 = true at hr
  simp [Program.evalInst,execInstWithSvc,execStr,checkAddrSPAligned,checkRegSPAligned,
    evalAddrMode,AddrMode.baseReg,MemWidth.bytes,Memory.writeSized,argReg,extendVal,hr]
  <;> rfl

private theorem storeBaseStep (p : Program) (s : State) (d : Nat)
    (hr : s.mem.canWrite (get s 0) 8 = true) :
    p.evalInst (storeBase d) s =
    (s.setMem (s.mem.write64 (get s 0) (get s d))).advancePC := by
  change s.mem.canWrite (s.readReg64 (.gpr 0#5)) 8 = true at hr
  simp [Program.evalInst,execInstWithSvc,execStr,checkAddrSPAligned,checkRegSPAligned,
    evalAddrMode,AddrMode.baseReg,MemWidth.bytes,Memory.writeSized,argReg,hr]
  <;> rfl

private structure Ready (e : Env) (m : Lantern.Reference.Memory) (a : Args)
    (xs : Values) (i : Nat) (s : State) : Prop where
  pc : s.pc = pcAt e i
  running : s.status = .Running
  sp : s.sp = e.state.sp
  fp : floatingState s = floatingState e.state
  saved : ∀ j, 18 ≤ j → j ≤ 30 → get s j = get e.state j
  loaded : e.prog.CodeLoaded s.mem
  read : ∀ p, Readable a p → s.mem.canRead p 1 = true
  write : ∀ p, Writable a p → s.mem.canWrite p 1 = true
  kept : Kept m a xs s.mem.read8

private def Runs (e : Env) (m : Lantern.Reference.Memory) (a : Args) (s : State) (log : List Event) :=
  ∃ f, DWalk e.prog e.mkEvent 0 s f log ∧ (machine).returned e f ∧
    (spec).result m a (get f 0).toNat f.mem.read8 ∧
    (∀ p, ¬Writable a p → f.mem.read8 p = m p)

variable {e : Env} {m : Lantern.Reference.Memory} {a : Args} {s : State} {xs : Values} {n i : Nat}


private theorem Ready.flags (h : Ready e m a xs i s) (p : PState) :
    Ready e m a xs (i+1) (s.setPState p).advancePC :=
  ⟨advancePcAt (s := s.setPState p) h.pc,h.running,h.sp,h.fp,h.saved,h.loaded,h.read,h.write,h.kept⟩

private theorem Ready.advance (h : Ready e m a xs i s) (j : Nat) (lo : j < 18)
    (v : BitVec 64) : Ready e m a xs (i+1) (put s j v).advancePC := by
  refine ⟨advancePcAt (s := put s j v) h.pc,h.running,h.sp,h.fp,?_,h.loaded,h.read,h.write,h.kept⟩
  intro r l u
  rw [getNext,getPutOther _ _ _ _ (apartReg l u lo),h.saved r l u]

private theorem putReg {s : State} {i : Nat} {ev : Event} {d : Nat} {x : BitVec 64}
    (h : let b := (put s d x).advancePC
         Fragment e s b ev ∧ Ready e m a xs (i+1) b) (small : d < 18) :
    ∃ b, Fragment e s b ev ∧ Ready e m a xs (i+1) b ∧ get b d = x ∧ b.pstate = s.pstate ∧
      ∀ k, k < 31 → k ≠ d → get b k = get s k := by
  refine ⟨_,h.1,h.2,?_,rfl,?_⟩
  · rw [getNext,getPutSame _ _ _ (by intro eq; have := congrArg BitVec.toNat eq; simp only [BitVec.toNat_ofNat] at this;omega)]
  · intro k hk ne
    rw [getNext,getPutOther]
    intro eq
    have := congrArg BitVec.toNat eq
    simp only [BitVec.toNat_ofNat] at this
    omega

private theorem cmpReg (ha : admitted e m a) {s : State} {i : Nat} (h : Ready e m a xs i s)
    (op : Instr) (hi : i < 48) (hw : instrs[i]! = op) (flags : PState)
    (step : e.prog.evalInst op s = (s.setPState flags).advancePC)
    (hx : isReturn op = false) (hy : isCall op = false)
    (eq : event op s = quiet e i) :
    ∃ b, Fragment e s b (quiet e i) ∧ Ready e m a xs (i+1) b ∧ b.pstate = flags ∧
      ∀ k, get b k = get s k := by
  refine ⟨_,?_,h.flags flags,rfl,fun _ => rfl⟩
  apply one (i := ⟨i,hi⟩) ha.1 h.loaded h.running h.pc
  all_goals rw [hw] <;> assumption

private theorem takeBranch (ha : admitted e m a) {s : State} {i : Nat} (h : Ready e m a xs i s)
    (op : Instr) (hi : i < 48) (hw : instrs[i]! = op) (target : Nat)
    (step : e.prog.evalInst op s = s.setPC (pcAt e target))
    (hx : isReturn op = false) (hy : isCall op = false)
    (eq : event op s = quiet e i) :
    ∃ b, Fragment e s b (quiet e i) ∧ Ready e m a xs target b ∧ b.pstate = s.pstate ∧
      ∀ k, get b k = get s k := by
  refine ⟨s.setPC (pcAt e target),?_,⟨rfl,h.running,h.sp,h.fp,h.saved,h.loaded,h.read,h.write,h.kept⟩,rfl,fun _ => rfl⟩
  apply one (i := ⟨i,hi⟩) ha.1 h.loaded h.running h.pc
  all_goals rw [hw] <;> assumption

private theorem addrVal {x : Nat} (h : x < 2^64) : (addr x).toNat = x := Nat.mod_eq_of_lt h

private theorem addrSum (x y : Nat) : addr x + addr y = addr (x+y) := by
  simp only [addr,BitVec.ofNat_add]



private theorem regStep (ha : admitted e m a) (h : Ready e m a xs i s)
    (op : Instr) (hi : i < 48) (hw : instrs[i]! = op) (d : Nat) (lo : d < 18) (v : BitVec 64)
    (step : e.prog.evalInst op s = (put s d v).advancePC)
    (hx : isReturn op = false) (hy : isCall op = false)
    (ev : Event) (eq : event op s = ev) :
    ∃ b, Fragment e s b ev ∧ Ready e m a xs (i+1) b ∧ get b d = v ∧ b.pstate = s.pstate ∧
      ∀ k, k < 31 → k ≠ d → get b k = get s k := by
  refine putReg (i := i) ⟨?_,h.advance d lo v⟩ lo
  apply one (i := ⟨i,hi⟩) ha.1 h.loaded h.running h.pc
  all_goals rw [hw] <;> assumption


def rd (e : Env) (i p : Nat) : Event :=
  ⟨pcAt e i,e.state.sp,[⟨false,addr p,8⟩],none⟩
def wr (e : Env) (i p : Nat) : Event :=
  ⟨pcAt e i,e.state.sp,[⟨true,addr p,8⟩],none⟩

def observe (e : Env) (a : Args) (r : Row) :=
  match r.2 with
  | .quiet => quiet e r.1
  | .epoch v => rd e r.1 (slot a v.toNat)
  | .count => rd e r.1 a.count
  | .rd j => rd e r.1 (cell a j)
  | .wr j => wr e r.1 (cell a j)

private theorem loc (base : get s 0 = addr a.entries) (idx : get s n = addr i) :
    get s 0 + (get s n <<< (3 : Nat)) = addr (cell a i) := by
  rw [base,idx,stride,← BitVec.ofNat_add];rfl

private theorem loadCell (ha : admitted e m a) (he : Entry m a) (h : Ready e m a xs i s)
    (op : Instr) (hi : i < 48) (hw : instrs[i]! = op) (d : Nat) (lo : d < 18)
    (idx : Nat) (hn : idx < a.xs.length)
    (ev : event op s = rd e i (cell a idx)) (nr : isReturn op = false) (nc : isCall op = false)
    (step : s.mem.canRead (addr (cell a idx)) 8 = true →
      e.prog.evalInst op s = (put s d (s.mem.read64 (addr (cell a idx)))).advancePC) :
    ∃ b, Fragment e s b (rd e i (cell a idx)) ∧ Ready e m a xs (i+1) b ∧
      get b d = addr (val xs idx) ∧ b.pstate = s.pstate ∧
      ∀ k, k < 31 → k ≠ d → get b k = get s k := by
  have perm := canRead8_of_canRead1 s.mem (addr (cell a idx)) (fun _ hj =>
    h.read _ (.inl (inside hn (addr_within_sub (cellFit he hn) (by decide : 0+8 ≤ 8) hj))))
  refine regStep ha h op hi hw d lo _ ?_ nr nc _ ev
  rw [step perm]
  have eq : s.mem.read64 (addr (cell a idx)) = addr (val xs idx) := by
    apply BitVec.eq_of_toNat_eq
    rw [read64_toNat_eq_u64At _ s.mem.read8 (fun _ => rfl),h.kept.read hn,addrVal (val_lt _ _)]
  rw [eq]

private theorem storeCell (ha : admitted e m a) (he : Entry m a) (h : Ready e m a xs i s)
    (op : Instr) (hi : i < 48) (hw : instrs[i]! = op) (idx : Nat) (hn : idx < a.xs.length)
    (x : EthLib.Consensus.ValidatorIndex)
    (ev : event op s = wr e i (cell a idx)) (nr : isReturn op = false) (nc : isCall op = false)
    (step : s.mem.canWrite (addr (cell a idx)) 8 = true →
      e.prog.evalInst op s = (s.setMem (s.mem.write64 (addr (cell a idx)) (addr x.toNat))).advancePC) :
    ∃ b, Fragment e s b (wr e i (cell a idx)) ∧ Ready e m a (xs.set idx x) (i+1) b ∧
      ∀ k, get b k = get s k := by
  let v := addr x.toNat
  let post := s.mem.write64 (addr (cell a idx)) v
  let b := (s.setMem post).advancePC
  have hf := cellFit he hn
  have perm := canWrite8_of_canWrite1 s.mem (addr (cell a idx)) (fun _ hj =>
    h.write _ (inside hn (addr_within_sub hf (by decide : 0+8 ≤ 8) hj)))
  refine ⟨b,?_,?_,fun _ => rfl⟩
  · apply one (i := ⟨i,hi⟩) ha.1 h.loaded h.running h.pc
    all_goals rw [hw]
    · exact nr
    · exact nc
    · exact step perm
    · exact ev
  · refine ⟨advancePcAt (s := s.setMem post) h.pc,h.running,h.sp,h.fp,h.saved,?_,?_,?_,?_⟩
    · exact codeAfterStore ha.1 hf v (fun q hq => ha.2.dataApart q (inside hn hq)) h.loaded
    · intro p hp
      have hr := h.read p hp
      change post.canRead p 1 = true
      simp only [post,Arm64.Memory.canRead,Arm64.Memory.allPerm,Arm64.Memory.allNoLazyFree,
        Bool.and_true,Bool.and_eq_true,perm_write64] at hr ⊢
      refine ⟨hr.1,?_⟩
      have hl : s.mem.isLazyFree p = false := by simpa using hr.2
      simp [isLazyFree_write64_false s.mem (addr (cell a idx)) p v hl]
    · intro p hp
      change post.canWrite p 1 = true
      simpa only [post,Arm64.Memory.canWrite,Arm64.Memory.allPerm,perm_write64] using h.write p hp
    · exact h.kept.put he hn x ((readLE_write64 s.mem _ v hf).trans
        (Nat.mod_eq_of_lt (UInt64.toNat_lt x))) (read8_write64_outside s.mem _ hf v)

private theorem countStep (ha : admitted e m a) (he : Entry m a)
    (h : Ready e m a a.xs 0 s) (mem : s.mem = e.state.mem) (ptr : get s 1 = addr a.count) :
    ∃ b, Fragment e s b (rd e 0 a.count) ∧ Ready e m a a.xs 1 b ∧
      get b 1 = addr a.xs.length ∧ b.pstate = s.pstate ∧
      ∀ k, k < 31 → k ≠ 1 → get b k = get s k := by
  have loc0 : get s 1 + 0 = addr a.count := (BitVec.add_zero (get s 1)).trans ptr
  refine regStep ha h (field 1 1 0) (by decide) rfl 1 (by decide) _ ?_ rfl rfl _
    (Event.mk.injEq .. |>.mpr ⟨h.pc,h.sp,congrArg (fun p => [DataAccess.mk false p 8]) loc0,rfl⟩)
  have perm : s.mem.canRead (get s 1 + 0) 8 = true := by
    rw [loc0]
    exact canRead8_of_canRead1 _ _ (fun _ hj => h.read _ (.inr (.inl
      (addr_within_sub he.countFit (by decide : 0+8 ≤ 8) hj))))
  have eq : e.state.mem.read64 (addr a.count) = addr a.xs.length := by
    apply BitVec.eq_of_toNat_eq
    rw [read64_toNat_eq_u64At _ _ ha.2.memory,he.size,addrVal (by have := he.sizeBound;omega)]
  rw [loadField _ _ _ _ _ perm,loc0,mem,eq]

private theorem finish (ha : admitted e m a)
    (h : Ready e m a (sort a.epochs a.xs) 46 s) :
    Runs e m a s [quiet e 46,quiet e 47] := by
  obtain ⟨b,frag,B,zero,_,_⟩ := regStep ha h (movZ 0 0) (by decide) rfl 0 (by decide) 0
    (movZStep _ _ _ _) rfl rfl (quiet e 46) (Event.mk.injEq .. |>.mpr ⟨h.pc,h.sp,rfl,rfl⟩)
  let f := b.setPC (ret e)
  have last : e.prog.evalInst retInst b = f := by
    rw [retStep,B.saved 30 (by decide) (by decide)];rfl
  have hit := fetch (s := b) (i := ⟨47,by decide⟩) ha.1 B.loaded B.pc
  change _ = some retInst at hit
  have done := DWalk.last (s := b) (prog := e.prog) (mkEv := e.mkEvent) B.running
    hit (by rfl) (by rw [last];exact B.running)
  have obs : e.mkEvent retInst b = quiet e 47 := by
    rw [ha.1.mkEvent]
    exact Event.mk.injEq .. |>.mpr ⟨B.pc,B.sp,rfl,rfl⟩
  rw [last,obs] at done
  refine ⟨f,frag _ _ done,⟨⟨rfl,B.sp,?_,?_⟩,B.fp⟩,⟨?_,B.kept.data⟩,B.kept.frame⟩
  · intro j lo up;exact B.saved j (by omega) (by omega)
  · exact B.saved 18 (by decide) (by decide)
  · change (get b 0).toNat = _
    rw [zero];rfl

private theorem condEQ (x y : BitVec 64) :
    ConditionHolds .EQ (AddWithCarry64 x (~~~y) true).2 = decide (x = y) := by
  simp only [ConditionHolds, subZ]
  apply Bool.eq_iff_iff.mpr
  simp only [beq_iff_eq, decide_eq_true_eq]
  bv_omega



private theorem condNE (x y : BitVec 64) :
    ConditionHolds .NE (AddWithCarry64 x (~~~y) true).2 = !decide (x = y) := by
  exact congrArg Bool.not (condEQ x y)


private theorem byteV (he : Entry m a) {x : UInt64} (hx : x ∈ a.xs) {j : Nat} (hj : j < 8) :
    Within a.table (128*a.countV) (addr (slot a x.toNat) + addr j) := by
  have w := addr_within_sub (slotFit he hx) (by decide : 0+8 ≤ 8) hj
  rw [Nat.add_zero] at w
  exact inTable he hx w

private theorem offsetVStep (p : Program) (s : State) (d x : Nat) :
    p.evalInst (offsetV d x) s =
    (put s d (get s 2 + (get s x <<< (7 : Nat)))).advancePC := by
  simp [Program.evalInst,execInstWithSvc,evalAddSub,State.writeReg,State.readReg,
    shiftVal,shift64,addWithCarry64_false_res]
  <;> rfl

private theorem loadEpoch (ha : admitted e m a) (he : Entry m a) (h : Ready e m a xs i s)
    (op : Instr) (hi : i < 48) (hw : instrs[i]! = op) (d : Nat) (lo : d < 18)
    (idx : Nat) (hn : word xs idx ∈ a.xs)
    (ev : event op s = rd e i (slot a (val xs idx))) (nr : isReturn op = false) (nc : isCall op = false)
    (step : s.mem.canRead (addr (slot a (val xs idx))) 8 = true →
      e.prog.evalInst op s = (put s d (s.mem.read64 (addr (slot a (val xs idx))))).advancePC) :
    ∃ b, Fragment e s b (rd e i (slot a (val xs idx))) ∧ Ready e m a xs (i+1) b ∧
      get b d = addr (epoch a xs idx) ∧ b.pstate = s.pstate ∧
      ∀ k, k < 31 → k ≠ d → get b k = get s k := by
  have perm := canRead8_of_canRead1 s.mem (addr (slot a (word xs idx).toNat)) (fun _ hj =>
    h.read _ (.inr (.inr (byteV he hn hj))))
  refine regStep ha h op hi hw d lo _ ?_ nr nc _ ev
  rw [step perm]
  have eq : s.mem.read64 (addr (slot a (val xs idx))) = addr (epoch a xs idx) := by
    apply BitVec.eq_of_toNat_eq
    rw [read64_toNat_eq_u64At _ s.mem.read8 (fun _ => rfl),h.kept.field he hn,addrVal (epoch_lt _ _ _)]
  rw [eq]


private def W (e : Env) (m : Lantern.Reference.Memory) (a : Args) : Obligation :=
  fun xs p rows => match p with
  | .p0 => ∀ s, Ready e m a xs 0 s →
      s.mem = e.state.mem →
      get s 0 = addr (a.entries) → get s 1 = addr (a.count) →
      get s 2 = addr (a.table) →
      Runs e m a s (rows.map (observe e a))
  | .p1 k n => ∀ s, Ready e m a xs 2 s →
      get s 0 = addr (a.entries) → get s 1 = addr (n) →
      get s 9 = addr (k) → get s 2 = addr (a.table) →
      Runs e m a s (rows.map (observe e a))
  | .p2 k n => ∀ s, Ready e m a xs 3 s →
      get s 0 = addr (a.entries) → get s 1 = addr (n) →
      get s 9 = addr (k+1) → get s 2 = addr (a.table) →
      Runs e m a s (rows.map (observe e a))
  | .p3 n => ∀ s, Ready e m a xs 6 s →
      get s 0 = addr (a.entries) → get s 1 = addr (n) →
      get s 9 = addr (0) → get s 2 = addr (a.table) →
      Runs e m a s (rows.map (observe e a))
  | .p4 n => ∀ s, Ready e m a xs 8 s →
      get s 0 = addr (a.entries) → get s 1 = addr (n+1) →
      get s 9 = addr (0) → get s 2 = addr (a.table) →
      Runs e m a s (rows.map (observe e a))
  | .p5 k n r => ∀ s, Ready e m a xs 14 s →
      get s 0 = addr (a.entries) → get s 1 = addr (n) →
      get s 9 = addr (k) → get s 3 = addr (r) →
      get s 2 = addr (a.table) →
      Runs e m a s (rows.map (observe e a))
  | .p6 k n r l => ∀ s, Ready e m a xs 18 s →
      get s 0 = addr (a.entries) → get s 1 = addr (n) →
      get s 9 = addr (k) → get s 3 = addr (r) →
      get s 5 = addr (l) → get s 2 = addr (a.table) →
      Runs e m a s (rows.map (observe e a))
  | .p7 k n r l => ∀ s, Ready e m a xs 22 s →
      get s 0 = addr (a.entries) → get s 1 = addr (n) →
      get s 9 = addr (k) → get s 3 = addr (r) →
      get s 5 = addr (l) → get s 7 = addr (val xs l) →
      get s 6 = addr (l+1) → get s 2 = addr (a.table) →
      Runs e m a s (rows.map (observe e a))
  | .p8 k n r c => ∀ s, Ready e m a xs 32 s →
      get s 0 = addr (a.entries) → get s 1 = addr (n) →
      get s 9 = addr (k) → get s 3 = addr (r) →
      get s 5 = addr (c) → get s 7 = addr (val xs c) →
      get s 2 = addr (a.table) →
      Runs e m a s (rows.map (observe e a))
  | .p9 k n r c => ∀ s, Ready e m a xs 41 s →
      get s 0 = addr (a.entries) → get s 1 = addr (n) →
      get s 9 = addr (k) → get s 3 = addr (r) →
      get s 5 = addr (c) → get s 7 = addr (val xs c) →
      get s 8 = addr (val xs r) → get s 2 = addr (a.table) →
      Runs e m a s (rows.map (observe e a))
  | .p10 k n => ∀ s, Ready e m a xs 45 s →
      get s 0 = addr (a.entries) → get s 1 = addr (n) →
      get s 9 = addr (k) → get s 2 = addr (a.table) →
      Runs e m a s (rows.map (observe e a))
  | .p11 => ∀ s, Ready e m a xs 46 s →
      Runs e m a s (rows.map (observe e a))

private theorem beginRun (ha : admitted e m a) (he : Entry m a)
    {tail : List Row} (rest : (W e m a) a.xs (.p1 (a.xs.length/2) a.xs.length) tail) :
    (W e m a) a.xs (.p0) (beginSort .arm ++ tail) := by
  intro s0 H0 mem R0_0 R0_1 R0_2
  obtain ⟨s1,F1,H1,R1_1,P1,K1⟩ := countStep ha he H0 mem R0_1
  obtain ⟨s2,F2,H2,R2_9,P2,K2⟩ := regStep ha H1 (lsr 9 1 1) (by decide) rfl 9 (by decide) (addr (a.xs.length/2))
    (by
      rw [lsrStep _ _ _ _ _ (by decide)]
      change (put s1 9 (get s1 1 >>> (1 : Nat))).advancePC = _
      rw [R1_1,half _ (by have := he.sizeBound;omega)])
    rfl rfl (quiet e 1) (Event.mk.injEq .. |>.mpr ⟨H1.pc,H1.sp,rfl,rfl⟩)
  obtain ⟨f,walk,post⟩ := rest s2 H2
    ((K2 0 (by decide) (by decide)).trans ((K1 0 (by decide) (by decide)).trans R0_0))
    ((K2 1 (by decide) (by decide)).trans R1_1)
    R2_9
    ((K2 2 (by decide) (by decide)).trans ((K1 2 (by decide) (by decide)).trans R0_2))
  exact ⟨f,F1 _ _ (F2 _ _ (walk)),post⟩

private theorem buildMore (ha : admitted e m a) (he : Entry m a) {xs : Values} {k n : Nat}
    (h0 : k+1 ≤ a.xs.length)
    {tail : List Row} (rest : (W e m a) xs (.p2 k n) tail) :
    (W e m a) xs (.p1 (k+1) n) (testBuild .arm ++ tail) := by
  intro s2 H2 R2_0 R2_1 R2_9 R2_2
  have B2 : ((get s2 9 != 0) == false) = false := by
    rw [R2_9]
    have lim := he.sizeBound
    have ne : addr (k+1) ≠ 0 := by
      intro h
      have eq := congrArg BitVec.toNat h
      rw [addrVal (by omega),show (0 : BitVec 64).toNat = 0 from rfl] at eq
      omega
    simp;exact ne
  obtain ⟨s3,F3,H3,P3,K3⟩ := takeBranch ha H2 (.cbz .W64 false (r 9) 16) (by decide) rfl 3
    (by
      rw [zeroBranch _ _ false 9 16 false B2]
      change s2.setPC (s2.pc + (4)) = _
      rw [H2.pc,pcAt,BitVec.add_assoc] <;> rfl)
    rfl rfl (Event.mk.injEq .. |>.mpr ⟨H2.pc,H2.sp,rfl,rfl⟩)
  obtain ⟨f,walk,post⟩ := rest s3 H3
    ((K3 0).trans R2_0)
    ((K3 1).trans R2_1)
    ((K3 9).trans R2_9)
    ((K3 2).trans R2_2)
  exact ⟨f,F3 _ _ (walk),post⟩

private theorem buildDone (ha : admitted e m a) (_he : Entry m a) {xs : Values} {n : Nat}
    {tail : List Row} (rest : (W e m a) xs (.p3 n) tail) :
    (W e m a) xs (.p1 0 n) (testBuild .arm ++ tail) := by
  intro s2 H2 R2_0 R2_1 R2_9 R2_2
  have B2 : ((get s2 9 != 0) == false) = true := by
    rw [R2_9]
    rfl
  obtain ⟨s3,F3,H3,P3,K3⟩ := takeBranch ha H2 (.cbz .W64 false (r 9) 16) (by decide) rfl 6
    (by
      rw [zeroBranch _ _ false 9 16 true B2]
      change s2.setPC (s2.pc + (16)) = _
      rw [H2.pc,pcAt,BitVec.add_assoc] <;> rfl)
    rfl rfl (Event.mk.injEq .. |>.mpr ⟨H2.pc,H2.sp,rfl,rfl⟩)
  obtain ⟨f,walk,post⟩ := rest s3 H3
    ((K3 0).trans R2_0)
    ((K3 1).trans R2_1)
    ((K3 9).trans R2_9)
    ((K3 2).trans R2_2)
  exact ⟨f,F3 _ _ (walk),post⟩

private theorem decStart (ha : admitted e m a) (_he : Entry m a) {xs : Values} {k n : Nat}
    (_h0 : k+1 ≤ a.xs.length)
    {tail : List Row} (rest : (W e m a) xs (.p5 k n k) tail) :
    (W e m a) xs (.p2 k n) (startBuild .arm ++ tail) := by
  intro s3 H3 R3_0 R3_1 R3_9 R3_2
  obtain ⟨s4,F4,H4,R4_9,P4,K4⟩ := regStep ha H3 (immOp .SUB 9 9 1) (by decide) rfl 9 (by decide) (addr (k))
    (by
      rw [decr,R3_9,Lantern.Reference.SortByEligibility.pred])
    rfl rfl (quiet e 3) (Event.mk.injEq .. |>.mpr ⟨H3.pc,H3.sp,rfl,rfl⟩)
  obtain ⟨s5,F5,H5,R5_3,P5,K5⟩ := regStep ha H4 (copyReg 3 9) (by decide) rfl 3 (by decide) (addr (k))
    (by
      rw [copyStep,R4_9])
    rfl rfl (quiet e 4) (Event.mk.injEq .. |>.mpr ⟨H4.pc,H4.sp,rfl,rfl⟩)
  obtain ⟨s6,F6,H6,P6,K6⟩ := takeBranch ha H5 (.b 36) (by decide) rfl 14
    (by
      change s5.setPC (s5.pc + (36)) = _
      rw [H5.pc,pcAt,BitVec.add_assoc] <;> rfl)
    rfl rfl (Event.mk.injEq .. |>.mpr ⟨H5.pc,H5.sp,rfl,rfl⟩)
  obtain ⟨f,walk,post⟩ := rest s6 H6
    ((K6 0).trans ((K5 0 (by decide) (by decide)).trans ((K4 0 (by decide) (by decide)).trans R3_0)))
    ((K6 1).trans ((K5 1 (by decide) (by decide)).trans ((K4 1 (by decide) (by decide)).trans R3_1)))
    ((K6 9).trans ((K5 9 (by decide) (by decide)).trans R4_9))
    ((K6 3).trans R5_3)
    ((K6 2).trans ((K5 2 (by decide) (by decide)).trans ((K4 2 (by decide) (by decide)).trans R3_2)))
  exact ⟨f,F4 _ _ (F5 _ _ (F6 _ _ (walk))),post⟩

private theorem small (ha : admitted e m a) (_he : Entry m a) {xs : Values} {n : Nat}
    (h0 : n < 2)
    {tail : List Row} (rest : (W e m a) xs (.p11) tail) :
    (W e m a) xs (.p3 n) (testEnd .arm ++ tail) := by
  intro s6 H6 R6_0 R6_1 R6_9 R6_2
  obtain ⟨s7,F7,H7,C7,K7⟩ := cmpReg ha H6 (cmpImm 1 2) (by decide) rfl
    (AddWithCarry64 (addr (n)) (~~~(addr (2))) true).2
    (by rw [cmpIStep,R6_1] <;> rfl) rfl rfl (Event.mk.injEq .. |>.mpr ⟨H6.pc,H6.sp,rfl,rfl⟩)
  have B7 : ConditionHolds .CC s7.pstate = true := by
    rw [C7,condCC]
    apply Bool.eq_iff_iff.mpr
    simp only [decide_eq_true_eq,BitVec.lt_def,Bool.false_eq_true,iff_true,iff_false,
      addrVal (by omega : (n) < 2^64), addrVal (by omega : (2) < 2^64)] <;> omega
  obtain ⟨s8,F8,H8,P8,K8⟩ := takeBranch ha H7 (.bCond .CC 156) (by decide) rfl 46
    (by
      rw [condBranch _ _ .CC _ true B7]
      change s7.setPC (s7.pc + (156)) = _
      rw [H7.pc,pcAt,BitVec.add_assoc] <;> rfl)
    rfl rfl (Event.mk.injEq .. |>.mpr ⟨H7.pc,H7.sp,rfl,rfl⟩)
  obtain ⟨f,walk,post⟩ := rest s8 H8
  exact ⟨f,F7 _ _ (F8 _ _ (walk)),post⟩

private theorem unsorted (ha : admitted e m a) (he : Entry m a) {xs : Values} {n : Nat}
    (h0 : 0 < n) (h1 : n < a.xs.length)
    {tail : List Row} (rest : (W e m a) xs (.p4 n) tail) :
    (W e m a) xs (.p3 (n+1)) (testEnd .arm ++ tail) := by
  intro s6 H6 R6_0 R6_1 R6_9 R6_2
  obtain ⟨s7,F7,H7,C7,K7⟩ := cmpReg ha H6 (cmpImm 1 2) (by decide) rfl
    (AddWithCarry64 (addr (n+1)) (~~~(addr (2))) true).2
    (by rw [cmpIStep,R6_1] <;> rfl) rfl rfl (Event.mk.injEq .. |>.mpr ⟨H6.pc,H6.sp,rfl,rfl⟩)
  have B7 : ConditionHolds .CC s7.pstate = false := by
    rw [C7,condCC]
    have lim := he.sizeBound
    apply Bool.eq_iff_iff.mpr
    simp only [decide_eq_true_eq,BitVec.lt_def,Bool.false_eq_true,iff_true,iff_false,
      addrVal (by omega : (n+1) < 2^64), addrVal (by omega : (2) < 2^64)] <;> omega
  obtain ⟨s8,F8,H8,P8,K8⟩ := takeBranch ha H7 (.bCond .CC 156) (by decide) rfl 8
    (by
      rw [condBranch _ _ .CC _ false B7]
      change s7.setPC (s7.pc + (4)) = _
      rw [H7.pc,pcAt,BitVec.add_assoc] <;> rfl)
    rfl rfl (Event.mk.injEq .. |>.mpr ⟨H7.pc,H7.sp,rfl,rfl⟩)
  obtain ⟨f,walk,post⟩ := rest s8 H8
    ((K8 0).trans ((K7 0).trans R6_0))
    ((K8 1).trans ((K7 1).trans R6_1))
    ((K8 9).trans ((K7 9).trans R6_9))
    ((K8 2).trans ((K7 2).trans R6_2))
  exact ⟨f,F7 _ _ (F8 _ _ (walk)),post⟩

private theorem removeMax (ha : admitted e m a) (he : Entry m a) {xs : Values} {n : Nat}
    (h0 : 0 < n) (h1 : n < a.xs.length)
    {tail : List Row} (rest : (W e m a) (exchange xs 0 n) (.p5 0 n 0) tail) :
    (W e m a) xs (.p4 n) (pull n .arm ++ tail) := by
  intro s8 H8 R8_0 R8_1 R8_9 R8_2
  obtain ⟨s9,F9,H9,R9_1,P9,K9⟩ := regStep ha H8 (immOp .SUB 1 1 1) (by decide) rfl 1 (by decide) (addr (n))
    (by
      rw [decr,R8_1,Lantern.Reference.SortByEligibility.pred])
    rfl rfl (quiet e 8) (Event.mk.injEq .. |>.mpr ⟨H8.pc,H8.sp,rfl,rfl⟩)
  have loc10 : get s9 0 + 0 = addr (cell a 0) :=
    (BitVec.add_zero _).trans ((K9 0 (by decide) (by decide)).trans R8_0)
  obtain ⟨s10,F10,H10,R10_5,P10,K10⟩ := loadCell ha he H9 (field 5 0 0) (by decide) rfl
    5 (by decide) 0 (by omega) (Event.mk.injEq .. |>.mpr ⟨H9.pc,H9.sp,congrArg (fun p => [DataAccess.mk false p 8]) loc10,rfl⟩) rfl rfl (by
      intro perm;rw [← loc10] at perm ⊢
      exact loadField _ _ _ _ _ perm)
  have loc11 := loc (a := a) ((K10 0 (by decide) (by decide)).trans ((K9 0 (by decide) (by decide)).trans R8_0)) ((K10 1 (by decide) (by decide)).trans R9_1)
  obtain ⟨s11,F11,H11,R11_6,P11,K11⟩ := loadCell ha he H10 (loadIdx 6 1) (by decide) rfl
    6 (by decide) n (by omega) (Event.mk.injEq .. |>.mpr ⟨H10.pc,H10.sp,congrArg (fun p => [DataAccess.mk false p 8]) loc11,rfl⟩) rfl rfl (by
      intro perm;rw [← loc11] at perm ⊢
      exact loadIdxStep _ _ _ _ perm)
  have loc12 : get s11 0 + 0 = addr (cell a 0) :=
    (BitVec.add_zero _).trans ((K11 0 (by decide) (by decide)).trans ((K10 0 (by decide) (by decide)).trans ((K9 0 (by decide) (by decide)).trans R8_0)))
  have base12 : get s11 0 = addr (cell a 0) := ((K11 0 (by decide) (by decide)).trans ((K10 0 (by decide) (by decide)).trans ((K9 0 (by decide) (by decide)).trans R8_0)))
  obtain ⟨s12,F12,H12,K12⟩ := storeCell ha he H11 (storeBase 6) (by decide) rfl
    0 (by omega) (word xs n) (Event.mk.injEq .. |>.mpr ⟨H11.pc,H11.sp,congrArg (fun p => [DataAccess.mk true p 8]) loc12,rfl⟩) rfl rfl (by
      intro perm;rw [← base12] at perm ⊢
      rw [storeBaseStep _ _ _ perm,R11_6] <;> rfl)
  have loc13 := loc (a := a) ((K12 0).trans ((K11 0 (by decide) (by decide)).trans ((K10 0 (by decide) (by decide)).trans ((K9 0 (by decide) (by decide)).trans R8_0)))) ((K12 1).trans ((K11 1 (by decide) (by decide)).trans ((K10 1 (by decide) (by decide)).trans R9_1)))
  have A12_5 := ((K12 5).trans ((K11 5 (by decide) (by decide)).trans R10_5))
  obtain ⟨s13,F13,H13,K13⟩ := storeCell ha he H12 (storeIdx 5 1) (by decide) rfl
    n (by omega) (word xs 0) (Event.mk.injEq .. |>.mpr ⟨H12.pc,H12.sp,congrArg (fun p => [DataAccess.mk true p 8]) loc13,rfl⟩) rfl rfl (by
      intro perm;rw [← loc13] at perm ⊢
      rw [storeIdxStep _ _ _ _ perm,A12_5] <;> rfl)
  obtain ⟨s14,F14,H14,R14_3,P14,K14⟩ := regStep ha H13 (movZ 3 0) (by decide) rfl 3 (by decide) (addr (0))
    (by
      exact movZStep _ _ _ _)
    rfl rfl (quiet e 13) (Event.mk.injEq .. |>.mpr ⟨H13.pc,H13.sp,rfl,rfl⟩)
  obtain ⟨f,walk,post⟩ := rest s14 H14
    ((K14 0 (by decide) (by decide)).trans ((K13 0).trans ((K12 0).trans ((K11 0 (by decide) (by decide)).trans ((K10 0 (by decide) (by decide)).trans ((K9 0 (by decide) (by decide)).trans R8_0))))))
    ((K14 1 (by decide) (by decide)).trans ((K13 1).trans ((K12 1).trans ((K11 1 (by decide) (by decide)).trans ((K10 1 (by decide) (by decide)).trans R9_1)))))
    ((K14 9 (by decide) (by decide)).trans ((K13 9).trans ((K12 9).trans ((K11 9 (by decide) (by decide)).trans ((K10 9 (by decide) (by decide)).trans ((K9 9 (by decide) (by decide)).trans R8_9))))))
    R14_3
    ((K14 2 (by decide) (by decide)).trans ((K13 2).trans ((K12 2).trans ((K11 2 (by decide) (by decide)).trans ((K10 2 (by decide) (by decide)).trans ((K9 2 (by decide) (by decide)).trans R8_2))))))
  exact ⟨f,F9 _ _ (F10 _ _ (F11 _ _ (F12 _ _ (F13 _ _ (F14 _ _ (walk)))))),post⟩

private theorem leaf (ha : admitted e m a) (he : Entry m a) {xs : Values} {k n r : Nat}
    (h0 : n ≤ a.xs.length) (h1 : r < n) (h2 : n ≤ 2*r+1)
    {tail : List Row} (rest : (W e m a) xs (.p10 k n) tail) :
    (W e m a) xs (.p5 k n r) (checkChild .arm ++ tail) := by
  intro s14 H14 R14_0 R14_1 R14_9 R14_3 R14_2
  obtain ⟨s15,F15,H15,R15_5,P15,K15⟩ := regStep ha H14 (lsl 5 3 1) (by decide) rfl 5 (by decide) (addr (2*r))
    (by
      rw [lslStep _ _ _ _ _ (by decide) (by decide)]
      change (put s14 5 (get s14 3 <<< (1 : Nat))).advancePC = _
      rw [R14_3,double])
    rfl rfl (quiet e 14) (Event.mk.injEq .. |>.mpr ⟨H14.pc,H14.sp,rfl,rfl⟩)
  obtain ⟨s16,F16,H16,R16_5,P16,K16⟩ := regStep ha H15 (immOp .ADD 5 5 1) (by decide) rfl 5 (by decide) (addr (2*r+1))
    (by
      rw [incStep,R15_5,← addrSum] <;> rfl)
    rfl rfl (quiet e 15) (Event.mk.injEq .. |>.mpr ⟨H15.pc,H15.sp,rfl,rfl⟩)
  have A16_1 := ((K16 1 (by decide) (by decide)).trans ((K15 1 (by decide) (by decide)).trans R14_1))
  obtain ⟨s17,F17,H17,C17,K17⟩ := cmpReg ha H16 (cmpRegOp 5 1) (by decide) rfl
    (AddWithCarry64 (addr (2*r+1)) (~~~(addr (n))) true).2
    (by unfold cmpRegOp;rw [cmpStep,R16_5,A16_1] <;> rfl) rfl rfl (Event.mk.injEq .. |>.mpr ⟨H16.pc,H16.sp,rfl,rfl⟩)
  have B17 : ConditionHolds .CS s17.pstate = true := by
    rw [C17,condCS]
    have lim := he.sizeBound
    apply Bool.eq_iff_iff.mpr
    simp only [decide_eq_true_eq,BitVec.lt_def,Bool.false_eq_true,iff_true,iff_false,
      addrVal (by omega : (2*r+1) < 2^64), addrVal (by omega : (n) < 2^64)] <;> omega
  obtain ⟨s18,F18,H18,P18,K18⟩ := takeBranch ha H17 (.bCond .CS 112) (by decide) rfl 45
    (by
      rw [condBranch _ _ .CS _ true B17]
      change s17.setPC (s17.pc + (112)) = _
      rw [H17.pc,pcAt,BitVec.add_assoc] <;> rfl)
    rfl rfl (Event.mk.injEq .. |>.mpr ⟨H17.pc,H17.sp,rfl,rfl⟩)
  obtain ⟨f,walk,post⟩ := rest s18 H18
    ((K18 0).trans ((K17 0).trans ((K16 0 (by decide) (by decide)).trans ((K15 0 (by decide) (by decide)).trans R14_0))))
    ((K18 1).trans ((K17 1).trans ((K16 1 (by decide) (by decide)).trans ((K15 1 (by decide) (by decide)).trans R14_1))))
    ((K18 9).trans ((K17 9).trans ((K16 9 (by decide) (by decide)).trans ((K15 9 (by decide) (by decide)).trans R14_9))))
    ((K18 2).trans ((K17 2).trans ((K16 2 (by decide) (by decide)).trans ((K15 2 (by decide) (by decide)).trans R14_2))))
  exact ⟨f,F15 _ _ (F16 _ _ (F17 _ _ (F18 _ _ (walk)))),post⟩

private theorem hasLeft (ha : admitted e m a) (he : Entry m a) {xs : Values} {k n r : Nat}
    (h0 : n ≤ a.xs.length) (h1 : 2*r+1 < n)
    {tail : List Row} (rest : (W e m a) xs (.p6 k n r (2*r+1)) tail) :
    (W e m a) xs (.p5 k n r) (checkChild .arm ++ tail) := by
  intro s14 H14 R14_0 R14_1 R14_9 R14_3 R14_2
  obtain ⟨s15,F15,H15,R15_5,P15,K15⟩ := regStep ha H14 (lsl 5 3 1) (by decide) rfl 5 (by decide) (addr (2*r))
    (by
      rw [lslStep _ _ _ _ _ (by decide) (by decide)]
      change (put s14 5 (get s14 3 <<< (1 : Nat))).advancePC = _
      rw [R14_3,double])
    rfl rfl (quiet e 14) (Event.mk.injEq .. |>.mpr ⟨H14.pc,H14.sp,rfl,rfl⟩)
  obtain ⟨s16,F16,H16,R16_5,P16,K16⟩ := regStep ha H15 (immOp .ADD 5 5 1) (by decide) rfl 5 (by decide) (addr (2*r+1))
    (by
      rw [incStep,R15_5,← addrSum] <;> rfl)
    rfl rfl (quiet e 15) (Event.mk.injEq .. |>.mpr ⟨H15.pc,H15.sp,rfl,rfl⟩)
  have A16_1 := ((K16 1 (by decide) (by decide)).trans ((K15 1 (by decide) (by decide)).trans R14_1))
  obtain ⟨s17,F17,H17,C17,K17⟩ := cmpReg ha H16 (cmpRegOp 5 1) (by decide) rfl
    (AddWithCarry64 (addr (2*r+1)) (~~~(addr (n))) true).2
    (by unfold cmpRegOp;rw [cmpStep,R16_5,A16_1] <;> rfl) rfl rfl (Event.mk.injEq .. |>.mpr ⟨H16.pc,H16.sp,rfl,rfl⟩)
  have B17 : ConditionHolds .CS s17.pstate = false := by
    rw [C17,condCS]
    have lim := he.sizeBound
    apply Bool.eq_iff_iff.mpr
    simp only [decide_eq_true_eq,BitVec.lt_def,Bool.false_eq_true,iff_true,iff_false,
      addrVal (by omega : (2*r+1) < 2^64), addrVal (by omega : (n) < 2^64)] <;> omega
  obtain ⟨s18,F18,H18,P18,K18⟩ := takeBranch ha H17 (.bCond .CS 112) (by decide) rfl 18
    (by
      rw [condBranch _ _ .CS _ false B17]
      change s17.setPC (s17.pc + (4)) = _
      rw [H17.pc,pcAt,BitVec.add_assoc] <;> rfl)
    rfl rfl (Event.mk.injEq .. |>.mpr ⟨H17.pc,H17.sp,rfl,rfl⟩)
  obtain ⟨f,walk,post⟩ := rest s18 H18
    ((K18 0).trans ((K17 0).trans ((K16 0 (by decide) (by decide)).trans ((K15 0 (by decide) (by decide)).trans R14_0))))
    ((K18 1).trans ((K17 1).trans ((K16 1 (by decide) (by decide)).trans ((K15 1 (by decide) (by decide)).trans R14_1))))
    ((K18 9).trans ((K17 9).trans ((K16 9 (by decide) (by decide)).trans ((K15 9 (by decide) (by decide)).trans R14_9))))
    ((K18 3).trans ((K17 3).trans ((K16 3 (by decide) (by decide)).trans ((K15 3 (by decide) (by decide)).trans R14_3))))
    ((K18 5).trans ((K17 5).trans R16_5))
    ((K18 2).trans ((K17 2).trans ((K16 2 (by decide) (by decide)).trans ((K15 2 (by decide) (by decide)).trans R14_2))))
  exact ⟨f,F15 _ _ (F16 _ _ (F17 _ _ (F18 _ _ (walk)))),post⟩

private theorem onlyLeft (ha : admitted e m a) (he : Entry m a) {xs : Values} {k n r l : Nat}
    (h0 : n ≤ a.xs.length) (h1 : l < n) (h2 : n ≤ l+1)
    {tail : List Row} (rest : (W e m a) xs (.p8 k n r l) tail) :
    (W e m a) xs (.p6 k n r l) (loadLeft l .arm ++ tail) := by
  intro s18 H18 R18_0 R18_1 R18_9 R18_3 R18_5 R18_2
  have loc19 := loc (a := a) R18_0 R18_5
  obtain ⟨s19,F19,H19,R19_7,P19,K19⟩ := loadCell ha he H18 (loadIdx 7 5) (by decide) rfl
    7 (by decide) l (by omega) (Event.mk.injEq .. |>.mpr ⟨H18.pc,H18.sp,congrArg (fun p => [DataAccess.mk false p 8]) loc19,rfl⟩) rfl rfl (by
      intro perm;rw [← loc19] at perm ⊢
      exact loadIdxStep _ _ _ _ perm)
  have A19_5 := ((K19 5 (by decide) (by decide)).trans R18_5)
  obtain ⟨s20,F20,H20,R20_6,P20,K20⟩ := regStep ha H19 (immOp .ADD 6 5 1) (by decide) rfl 6 (by decide) (addr (l+1))
    (by
      rw [incStep,A19_5,← addrSum] <;> rfl)
    rfl rfl (quiet e 19) (Event.mk.injEq .. |>.mpr ⟨H19.pc,H19.sp,rfl,rfl⟩)
  have A20_1 := ((K20 1 (by decide) (by decide)).trans ((K19 1 (by decide) (by decide)).trans R18_1))
  obtain ⟨s21,F21,H21,C21,K21⟩ := cmpReg ha H20 (cmpRegOp 6 1) (by decide) rfl
    (AddWithCarry64 (addr (l+1)) (~~~(addr (n))) true).2
    (by unfold cmpRegOp;rw [cmpStep,R20_6,A20_1] <;> rfl) rfl rfl (Event.mk.injEq .. |>.mpr ⟨H20.pc,H20.sp,rfl,rfl⟩)
  have B21 : ConditionHolds .CS s21.pstate = true := by
    rw [C21,condCS]
    have lim := he.sizeBound
    apply Bool.eq_iff_iff.mpr
    simp only [decide_eq_true_eq,BitVec.lt_def,Bool.false_eq_true,iff_true,iff_false,
      addrVal (by omega : (l+1) < 2^64), addrVal (by omega : (n) < 2^64)] <;> omega
  obtain ⟨s22,F22,H22,P22,K22⟩ := takeBranch ha H21 (.bCond .CS 44) (by decide) rfl 32
    (by
      rw [condBranch _ _ .CS _ true B21]
      change s21.setPC (s21.pc + (44)) = _
      rw [H21.pc,pcAt,BitVec.add_assoc] <;> rfl)
    rfl rfl (Event.mk.injEq .. |>.mpr ⟨H21.pc,H21.sp,rfl,rfl⟩)
  obtain ⟨f,walk,post⟩ := rest s22 H22
    ((K22 0).trans ((K21 0).trans ((K20 0 (by decide) (by decide)).trans ((K19 0 (by decide) (by decide)).trans R18_0))))
    ((K22 1).trans ((K21 1).trans ((K20 1 (by decide) (by decide)).trans ((K19 1 (by decide) (by decide)).trans R18_1))))
    ((K22 9).trans ((K21 9).trans ((K20 9 (by decide) (by decide)).trans ((K19 9 (by decide) (by decide)).trans R18_9))))
    ((K22 3).trans ((K21 3).trans ((K20 3 (by decide) (by decide)).trans ((K19 3 (by decide) (by decide)).trans R18_3))))
    ((K22 5).trans ((K21 5).trans ((K20 5 (by decide) (by decide)).trans ((K19 5 (by decide) (by decide)).trans R18_5))))
    ((K22 7).trans ((K21 7).trans ((K20 7 (by decide) (by decide)).trans R19_7)))
    ((K22 2).trans ((K21 2).trans ((K20 2 (by decide) (by decide)).trans ((K19 2 (by decide) (by decide)).trans R18_2))))
  exact ⟨f,F19 _ _ (F20 _ _ (F21 _ _ (F22 _ _ (walk)))),post⟩

private theorem both (ha : admitted e m a) (he : Entry m a) {xs : Values} {k n r l : Nat}
    (h0 : n ≤ a.xs.length) (h1 : l+1 < n)
    {tail : List Row} (rest : (W e m a) xs (.p7 k n r l) tail) :
    (W e m a) xs (.p6 k n r l) (loadLeft l .arm ++ tail) := by
  intro s18 H18 R18_0 R18_1 R18_9 R18_3 R18_5 R18_2
  have loc19 := loc (a := a) R18_0 R18_5
  obtain ⟨s19,F19,H19,R19_7,P19,K19⟩ := loadCell ha he H18 (loadIdx 7 5) (by decide) rfl
    7 (by decide) l (by omega) (Event.mk.injEq .. |>.mpr ⟨H18.pc,H18.sp,congrArg (fun p => [DataAccess.mk false p 8]) loc19,rfl⟩) rfl rfl (by
      intro perm;rw [← loc19] at perm ⊢
      exact loadIdxStep _ _ _ _ perm)
  have A19_5 := ((K19 5 (by decide) (by decide)).trans R18_5)
  obtain ⟨s20,F20,H20,R20_6,P20,K20⟩ := regStep ha H19 (immOp .ADD 6 5 1) (by decide) rfl 6 (by decide) (addr (l+1))
    (by
      rw [incStep,A19_5,← addrSum] <;> rfl)
    rfl rfl (quiet e 19) (Event.mk.injEq .. |>.mpr ⟨H19.pc,H19.sp,rfl,rfl⟩)
  have A20_1 := ((K20 1 (by decide) (by decide)).trans ((K19 1 (by decide) (by decide)).trans R18_1))
  obtain ⟨s21,F21,H21,C21,K21⟩ := cmpReg ha H20 (cmpRegOp 6 1) (by decide) rfl
    (AddWithCarry64 (addr (l+1)) (~~~(addr (n))) true).2
    (by unfold cmpRegOp;rw [cmpStep,R20_6,A20_1] <;> rfl) rfl rfl (Event.mk.injEq .. |>.mpr ⟨H20.pc,H20.sp,rfl,rfl⟩)
  have B21 : ConditionHolds .CS s21.pstate = false := by
    rw [C21,condCS]
    have lim := he.sizeBound
    apply Bool.eq_iff_iff.mpr
    simp only [decide_eq_true_eq,BitVec.lt_def,Bool.false_eq_true,iff_true,iff_false,
      addrVal (by omega : (l+1) < 2^64), addrVal (by omega : (n) < 2^64)] <;> omega
  obtain ⟨s22,F22,H22,P22,K22⟩ := takeBranch ha H21 (.bCond .CS 44) (by decide) rfl 22
    (by
      rw [condBranch _ _ .CS _ false B21]
      change s21.setPC (s21.pc + (4)) = _
      rw [H21.pc,pcAt,BitVec.add_assoc] <;> rfl)
    rfl rfl (Event.mk.injEq .. |>.mpr ⟨H21.pc,H21.sp,rfl,rfl⟩)
  obtain ⟨f,walk,post⟩ := rest s22 H22
    ((K22 0).trans ((K21 0).trans ((K20 0 (by decide) (by decide)).trans ((K19 0 (by decide) (by decide)).trans R18_0))))
    ((K22 1).trans ((K21 1).trans ((K20 1 (by decide) (by decide)).trans ((K19 1 (by decide) (by decide)).trans R18_1))))
    ((K22 9).trans ((K21 9).trans ((K20 9 (by decide) (by decide)).trans ((K19 9 (by decide) (by decide)).trans R18_9))))
    ((K22 3).trans ((K21 3).trans ((K20 3 (by decide) (by decide)).trans ((K19 3 (by decide) (by decide)).trans R18_3))))
    ((K22 5).trans ((K21 5).trans ((K20 5 (by decide) (by decide)).trans ((K19 5 (by decide) (by decide)).trans R18_5))))
    ((K22 7).trans ((K21 7).trans ((K20 7 (by decide) (by decide)).trans R19_7)))
    ((K22 6).trans ((K21 6).trans R20_6))
    ((K22 2).trans ((K21 2).trans ((K20 2 (by decide) (by decide)).trans ((K19 2 (by decide) (by decide)).trans R18_2))))
  exact ⟨f,F19 _ _ (F20 _ _ (F21 _ _ (F22 _ _ (walk)))),post⟩

private theorem largerTie (ha : admitted e m a) (he : Entry m a) {xs : Values} {k n r l : Nat}
    (h0 : l+1 < a.xs.length) (h1 : rank a xs l < rank a xs (l+1)) (h2 : word xs (l+1) ∈ a.xs) (h3 : word xs l ∈ a.xs) (h4 : epoch a xs (l+1) = epoch a xs l)
    {tail : List Row} (rest : (W e m a) xs (.p8 k n r (l+1)) tail) :
    (W e m a) xs (.p7 k n r l) (largerTiePath xs l .arm ++ tail) := by
  intro s22 H22 R22_0 R22_1 R22_9 R22_3 R22_5 R22_7 R22_6 R22_2
  have cmpKey := compareKey a xs (l+1) l
  have loc23 := loc (a := a) R22_0 R22_6
  obtain ⟨s23,F23,H23,R23_8,P23,K23⟩ := loadCell ha he H22 (loadIdx 8 6) (by decide) rfl
    8 (by decide) (l+1) h0 (Event.mk.injEq .. |>.mpr ⟨H22.pc,H22.sp,congrArg (fun p => [DataAccess.mk false p 8]) loc23,rfl⟩) rfl rfl (by
      intro perm;rw [← loc23] at perm ⊢
      exact loadIdxStep _ _ _ _ perm)
  have A23_2 := ((K23 2 (by decide) (by decide)).trans R22_2)
  obtain ⟨s24,F24,H24,R24_14,P24,K24⟩ := regStep ha H23 (offsetV 14 8) (by decide) rfl 14 (by decide) (addr (a.table+128*(val xs (l+1))))
    (by
      rw [offsetVStep,A23_2,R23_8,strideV,← BitVec.ofNat_add])
    rfl rfl (quiet e 23) (Event.mk.injEq .. |>.mpr ⟨H23.pc,H23.sp,rfl,rfl⟩)
  have loc25 : get s24 14 + 96 = addr (slot a (val xs (l+1))) := by
    rw [R24_14,show (96 : BitVec 64) = addr 96 from rfl,← BitVec.ofNat_add];rfl
  obtain ⟨s25,F25,H25,R25_14,P25,K25⟩ := loadEpoch ha he H24 (field 14 14 96) (by decide) rfl
    14 (by decide) (l+1) h2 (Event.mk.injEq .. |>.mpr ⟨H24.pc,H24.sp,congrArg (fun p => [DataAccess.mk false p 8]) loc25,rfl⟩) rfl rfl (by
      intro perm;rw [← loc25] at perm ⊢
      exact loadField _ _ _ _ _ perm)
  have A25_2 := ((K25 2 (by decide) (by decide)).trans ((K24 2 (by decide) (by decide)).trans ((K23 2 (by decide) (by decide)).trans R22_2)))
  have A25_7 := ((K25 7 (by decide) (by decide)).trans ((K24 7 (by decide) (by decide)).trans ((K23 7 (by decide) (by decide)).trans R22_7)))
  obtain ⟨s26,F26,H26,R26_15,P26,K26⟩ := regStep ha H25 (offsetV 15 7) (by decide) rfl 15 (by decide) (addr (a.table+128*(val xs l)))
    (by
      rw [offsetVStep,A25_2,A25_7,strideV,← BitVec.ofNat_add])
    rfl rfl (quiet e 25) (Event.mk.injEq .. |>.mpr ⟨H25.pc,H25.sp,rfl,rfl⟩)
  have loc27 : get s26 15 + 96 = addr (slot a (val xs l)) := by
    rw [R26_15,show (96 : BitVec 64) = addr 96 from rfl,← BitVec.ofNat_add];rfl
  obtain ⟨s27,F27,H27,R27_15,P27,K27⟩ := loadEpoch ha he H26 (field 15 15 96) (by decide) rfl
    15 (by decide) l h3 (Event.mk.injEq .. |>.mpr ⟨H26.pc,H26.sp,congrArg (fun p => [DataAccess.mk false p 8]) loc27,rfl⟩) rfl rfl (by
      intro perm;rw [← loc27] at perm ⊢
      exact loadField _ _ _ _ _ perm)
  have A27_14 := ((K27 14 (by decide) (by decide)).trans ((K26 14 (by decide) (by decide)).trans R25_14))
  obtain ⟨s28,F28,H28,C28,K28⟩ := cmpReg ha H27 (cmpRegOp 14 15) (by decide) rfl
    (AddWithCarry64 (addr (epoch a xs (l+1))) (~~~(addr (epoch a xs l))) true).2
    (by unfold cmpRegOp;rw [cmpStep,A27_14,R27_15] <;> rfl) rfl rfl (Event.mk.injEq .. |>.mpr ⟨H27.pc,H27.sp,rfl,rfl⟩)
  have B28 : ConditionHolds .NE s28.pstate = false := by
    rw [C28,condNE]
    apply Bool.eq_iff_iff.mpr
    simp only [Bool.not_eq_true',decide_eq_false_iff_not,Bool.false_eq_true,iff_true,iff_false,← BitVec.toNat_inj,addrVal (epoch_lt _ _ _),addrVal (epoch_lt _ _ _)] <;> omega
  obtain ⟨s29,F29,H29,P29,K29⟩ := takeBranch ha H28 (.bCond .NE 8) (by decide) rfl 29
    (by
      rw [condBranch _ _ .NE _ false B28]
      change s28.setPC (s28.pc + (4)) = _
      rw [H28.pc,pcAt,BitVec.add_assoc] <;> rfl)
    rfl rfl (Event.mk.injEq .. |>.mpr ⟨H28.pc,H28.sp,rfl,rfl⟩)
  have A29_8 := ((K29 8).trans ((K28 8).trans ((K27 8 (by decide) (by decide)).trans ((K26 8 (by decide) (by decide)).trans ((K25 8 (by decide) (by decide)).trans ((K24 8 (by decide) (by decide)).trans R23_8))))))
  have A29_7 := ((K29 7).trans ((K28 7).trans ((K27 7 (by decide) (by decide)).trans ((K26 7 (by decide) (by decide)).trans ((K25 7 (by decide) (by decide)).trans ((K24 7 (by decide) (by decide)).trans ((K23 7 (by decide) (by decide)).trans R22_7)))))))
  obtain ⟨s30,F30,H30,C30,K30⟩ := cmpReg ha H29 (cmpRegOp 8 7) (by decide) rfl
    (AddWithCarry64 (addr (val xs (l+1))) (~~~(addr (val xs l))) true).2
    (by unfold cmpRegOp;rw [cmpStep,A29_8,A29_7] <;> rfl) rfl rfl (Event.mk.injEq .. |>.mpr ⟨H29.pc,H29.sp,rfl,rfl⟩)
  have above : ConditionHolds .HI s30.pstate = true := by
    rw [C30,condHI,addrVal (val_lt _ _),addrVal (val_lt _ _)]
    apply Bool.eq_iff_iff.mpr
    simp only [decide_eq_true_eq,Bool.false_eq_true,iff_true,iff_false] <;> omega
  have A30_6 := ((K30 6).trans ((K29 6).trans ((K28 6).trans ((K27 6 (by decide) (by decide)).trans ((K26 6 (by decide) (by decide)).trans ((K25 6 (by decide) (by decide)).trans ((K24 6 (by decide) (by decide)).trans ((K23 6 (by decide) (by decide)).trans R22_6))))))))
  obtain ⟨s31,F31,H31,R31_5,P31,K31⟩ := regStep ha H30 (pick 5 6) (by decide) rfl 5 (by decide) (addr (l+1))
    (by
      rw [pickStep,above]
      simp only [Bool.false_eq_true,ite_false,ite_true,A30_6])
    rfl rfl (quiet e 30) (Event.mk.injEq .. |>.mpr ⟨H30.pc,H30.sp,rfl,rfl⟩)
  have A31_8 := ((K31 8 (by decide) (by decide)).trans ((K30 8).trans ((K29 8).trans ((K28 8).trans ((K27 8 (by decide) (by decide)).trans ((K26 8 (by decide) (by decide)).trans ((K25 8 (by decide) (by decide)).trans ((K24 8 (by decide) (by decide)).trans R23_8))))))))
  obtain ⟨s32,F32,H32,R32_7,P32,K32⟩ := regStep ha H31 (pick 7 8) (by decide) rfl 7 (by decide) (addr (val xs (l+1)))
    (by
      rw [pickStep,P31,above]
      simp only [Bool.false_eq_true,ite_false,ite_true,A31_8])
    rfl rfl (quiet e 31) (Event.mk.injEq .. |>.mpr ⟨H31.pc,H31.sp,rfl,rfl⟩)
  obtain ⟨f,walk,post⟩ := rest s32 H32
    ((K32 0 (by decide) (by decide)).trans ((K31 0 (by decide) (by decide)).trans ((K30 0).trans ((K29 0).trans ((K28 0).trans ((K27 0 (by decide) (by decide)).trans ((K26 0 (by decide) (by decide)).trans ((K25 0 (by decide) (by decide)).trans ((K24 0 (by decide) (by decide)).trans ((K23 0 (by decide) (by decide)).trans R22_0))))))))))
    ((K32 1 (by decide) (by decide)).trans ((K31 1 (by decide) (by decide)).trans ((K30 1).trans ((K29 1).trans ((K28 1).trans ((K27 1 (by decide) (by decide)).trans ((K26 1 (by decide) (by decide)).trans ((K25 1 (by decide) (by decide)).trans ((K24 1 (by decide) (by decide)).trans ((K23 1 (by decide) (by decide)).trans R22_1))))))))))
    ((K32 9 (by decide) (by decide)).trans ((K31 9 (by decide) (by decide)).trans ((K30 9).trans ((K29 9).trans ((K28 9).trans ((K27 9 (by decide) (by decide)).trans ((K26 9 (by decide) (by decide)).trans ((K25 9 (by decide) (by decide)).trans ((K24 9 (by decide) (by decide)).trans ((K23 9 (by decide) (by decide)).trans R22_9))))))))))
    ((K32 3 (by decide) (by decide)).trans ((K31 3 (by decide) (by decide)).trans ((K30 3).trans ((K29 3).trans ((K28 3).trans ((K27 3 (by decide) (by decide)).trans ((K26 3 (by decide) (by decide)).trans ((K25 3 (by decide) (by decide)).trans ((K24 3 (by decide) (by decide)).trans ((K23 3 (by decide) (by decide)).trans R22_3))))))))))
    ((K32 5 (by decide) (by decide)).trans R31_5)
    R32_7
    ((K32 2 (by decide) (by decide)).trans ((K31 2 (by decide) (by decide)).trans ((K30 2).trans ((K29 2).trans ((K28 2).trans ((K27 2 (by decide) (by decide)).trans ((K26 2 (by decide) (by decide)).trans ((K25 2 (by decide) (by decide)).trans ((K24 2 (by decide) (by decide)).trans ((K23 2 (by decide) (by decide)).trans R22_2))))))))))
  exact ⟨f,F23 _ _ (F24 _ _ (F25 _ _ (F26 _ _ (F27 _ _ (F28 _ _ (F29 _ _ (F30 _ _ (F31 _ _ (F32 _ _ (walk)))))))))),post⟩

private theorem largerDiff (ha : admitted e m a) (he : Entry m a) {xs : Values} {k n r l : Nat}
    (h0 : l+1 < a.xs.length) (h1 : rank a xs l < rank a xs (l+1)) (h2 : word xs (l+1) ∈ a.xs) (h3 : word xs l ∈ a.xs) (h4 : epoch a xs (l+1) ≠ epoch a xs l)
    {tail : List Row} (rest : (W e m a) xs (.p8 k n r (l+1)) tail) :
    (W e m a) xs (.p7 k n r l) (largerDiffPath xs l .arm ++ tail) := by
  intro s22 H22 R22_0 R22_1 R22_9 R22_3 R22_5 R22_7 R22_6 R22_2
  have cmpKey := compareKey a xs (l+1) l
  have loc23 := loc (a := a) R22_0 R22_6
  obtain ⟨s23,F23,H23,R23_8,P23,K23⟩ := loadCell ha he H22 (loadIdx 8 6) (by decide) rfl
    8 (by decide) (l+1) h0 (Event.mk.injEq .. |>.mpr ⟨H22.pc,H22.sp,congrArg (fun p => [DataAccess.mk false p 8]) loc23,rfl⟩) rfl rfl (by
      intro perm;rw [← loc23] at perm ⊢
      exact loadIdxStep _ _ _ _ perm)
  have A23_2 := ((K23 2 (by decide) (by decide)).trans R22_2)
  obtain ⟨s24,F24,H24,R24_14,P24,K24⟩ := regStep ha H23 (offsetV 14 8) (by decide) rfl 14 (by decide) (addr (a.table+128*(val xs (l+1))))
    (by
      rw [offsetVStep,A23_2,R23_8,strideV,← BitVec.ofNat_add])
    rfl rfl (quiet e 23) (Event.mk.injEq .. |>.mpr ⟨H23.pc,H23.sp,rfl,rfl⟩)
  have loc25 : get s24 14 + 96 = addr (slot a (val xs (l+1))) := by
    rw [R24_14,show (96 : BitVec 64) = addr 96 from rfl,← BitVec.ofNat_add];rfl
  obtain ⟨s25,F25,H25,R25_14,P25,K25⟩ := loadEpoch ha he H24 (field 14 14 96) (by decide) rfl
    14 (by decide) (l+1) h2 (Event.mk.injEq .. |>.mpr ⟨H24.pc,H24.sp,congrArg (fun p => [DataAccess.mk false p 8]) loc25,rfl⟩) rfl rfl (by
      intro perm;rw [← loc25] at perm ⊢
      exact loadField _ _ _ _ _ perm)
  have A25_2 := ((K25 2 (by decide) (by decide)).trans ((K24 2 (by decide) (by decide)).trans ((K23 2 (by decide) (by decide)).trans R22_2)))
  have A25_7 := ((K25 7 (by decide) (by decide)).trans ((K24 7 (by decide) (by decide)).trans ((K23 7 (by decide) (by decide)).trans R22_7)))
  obtain ⟨s26,F26,H26,R26_15,P26,K26⟩ := regStep ha H25 (offsetV 15 7) (by decide) rfl 15 (by decide) (addr (a.table+128*(val xs l)))
    (by
      rw [offsetVStep,A25_2,A25_7,strideV,← BitVec.ofNat_add])
    rfl rfl (quiet e 25) (Event.mk.injEq .. |>.mpr ⟨H25.pc,H25.sp,rfl,rfl⟩)
  have loc27 : get s26 15 + 96 = addr (slot a (val xs l)) := by
    rw [R26_15,show (96 : BitVec 64) = addr 96 from rfl,← BitVec.ofNat_add];rfl
  obtain ⟨s27,F27,H27,R27_15,P27,K27⟩ := loadEpoch ha he H26 (field 15 15 96) (by decide) rfl
    15 (by decide) l h3 (Event.mk.injEq .. |>.mpr ⟨H26.pc,H26.sp,congrArg (fun p => [DataAccess.mk false p 8]) loc27,rfl⟩) rfl rfl (by
      intro perm;rw [← loc27] at perm ⊢
      exact loadField _ _ _ _ _ perm)
  have A27_14 := ((K27 14 (by decide) (by decide)).trans ((K26 14 (by decide) (by decide)).trans R25_14))
  obtain ⟨s28,F28,H28,C28,K28⟩ := cmpReg ha H27 (cmpRegOp 14 15) (by decide) rfl
    (AddWithCarry64 (addr (epoch a xs (l+1))) (~~~(addr (epoch a xs l))) true).2
    (by unfold cmpRegOp;rw [cmpStep,A27_14,R27_15] <;> rfl) rfl rfl (Event.mk.injEq .. |>.mpr ⟨H27.pc,H27.sp,rfl,rfl⟩)
  have B28 : ConditionHolds .NE s28.pstate = true := by
    rw [C28,condNE]
    apply Bool.eq_iff_iff.mpr
    simp only [Bool.not_eq_true',decide_eq_false_iff_not,Bool.false_eq_true,iff_true,iff_false,← BitVec.toNat_inj,addrVal (epoch_lt _ _ _),addrVal (epoch_lt _ _ _)] <;> omega
  obtain ⟨s30,F30,H30,P30,K30⟩ := takeBranch ha H28 (.bCond .NE 8) (by decide) rfl 30
    (by
      rw [condBranch _ _ .NE _ true B28]
      change s28.setPC (s28.pc + (8)) = _
      rw [H28.pc,pcAt,BitVec.add_assoc] <;> rfl)
    rfl rfl (Event.mk.injEq .. |>.mpr ⟨H28.pc,H28.sp,rfl,rfl⟩)
  have C30 := P30.trans C28
  have above : ConditionHolds .HI s30.pstate = true := by
    rw [C30,condHI,addrVal (epoch_lt _ _ _),addrVal (epoch_lt _ _ _)]
    apply Bool.eq_iff_iff.mpr
    simp only [decide_eq_true_eq,Bool.false_eq_true,iff_true,iff_false] <;> omega
  have A30_6 := ((K30 6).trans ((K28 6).trans ((K27 6 (by decide) (by decide)).trans ((K26 6 (by decide) (by decide)).trans ((K25 6 (by decide) (by decide)).trans ((K24 6 (by decide) (by decide)).trans ((K23 6 (by decide) (by decide)).trans R22_6)))))))
  obtain ⟨s31,F31,H31,R31_5,P31,K31⟩ := regStep ha H30 (pick 5 6) (by decide) rfl 5 (by decide) (addr (l+1))
    (by
      rw [pickStep,above]
      simp only [Bool.false_eq_true,ite_false,ite_true,A30_6])
    rfl rfl (quiet e 30) (Event.mk.injEq .. |>.mpr ⟨H30.pc,H30.sp,rfl,rfl⟩)
  have A31_8 := ((K31 8 (by decide) (by decide)).trans ((K30 8).trans ((K28 8).trans ((K27 8 (by decide) (by decide)).trans ((K26 8 (by decide) (by decide)).trans ((K25 8 (by decide) (by decide)).trans ((K24 8 (by decide) (by decide)).trans R23_8)))))))
  obtain ⟨s32,F32,H32,R32_7,P32,K32⟩ := regStep ha H31 (pick 7 8) (by decide) rfl 7 (by decide) (addr (val xs (l+1)))
    (by
      rw [pickStep,P31,above]
      simp only [Bool.false_eq_true,ite_false,ite_true,A31_8])
    rfl rfl (quiet e 31) (Event.mk.injEq .. |>.mpr ⟨H31.pc,H31.sp,rfl,rfl⟩)
  obtain ⟨f,walk,post⟩ := rest s32 H32
    ((K32 0 (by decide) (by decide)).trans ((K31 0 (by decide) (by decide)).trans ((K30 0).trans ((K28 0).trans ((K27 0 (by decide) (by decide)).trans ((K26 0 (by decide) (by decide)).trans ((K25 0 (by decide) (by decide)).trans ((K24 0 (by decide) (by decide)).trans ((K23 0 (by decide) (by decide)).trans R22_0)))))))))
    ((K32 1 (by decide) (by decide)).trans ((K31 1 (by decide) (by decide)).trans ((K30 1).trans ((K28 1).trans ((K27 1 (by decide) (by decide)).trans ((K26 1 (by decide) (by decide)).trans ((K25 1 (by decide) (by decide)).trans ((K24 1 (by decide) (by decide)).trans ((K23 1 (by decide) (by decide)).trans R22_1)))))))))
    ((K32 9 (by decide) (by decide)).trans ((K31 9 (by decide) (by decide)).trans ((K30 9).trans ((K28 9).trans ((K27 9 (by decide) (by decide)).trans ((K26 9 (by decide) (by decide)).trans ((K25 9 (by decide) (by decide)).trans ((K24 9 (by decide) (by decide)).trans ((K23 9 (by decide) (by decide)).trans R22_9)))))))))
    ((K32 3 (by decide) (by decide)).trans ((K31 3 (by decide) (by decide)).trans ((K30 3).trans ((K28 3).trans ((K27 3 (by decide) (by decide)).trans ((K26 3 (by decide) (by decide)).trans ((K25 3 (by decide) (by decide)).trans ((K24 3 (by decide) (by decide)).trans ((K23 3 (by decide) (by decide)).trans R22_3)))))))))
    ((K32 5 (by decide) (by decide)).trans R31_5)
    R32_7
    ((K32 2 (by decide) (by decide)).trans ((K31 2 (by decide) (by decide)).trans ((K30 2).trans ((K28 2).trans ((K27 2 (by decide) (by decide)).trans ((K26 2 (by decide) (by decide)).trans ((K25 2 (by decide) (by decide)).trans ((K24 2 (by decide) (by decide)).trans ((K23 2 (by decide) (by decide)).trans R22_2)))))))))
  exact ⟨f,F23 _ _ (F24 _ _ (F25 _ _ (F26 _ _ (F27 _ _ (F28 _ _ (F30 _ _ (F31 _ _ (F32 _ _ (walk))))))))),post⟩

private theorem smallerTie (ha : admitted e m a) (he : Entry m a) {xs : Values} {k n r l : Nat}
    (h0 : l+1 < a.xs.length) (h1 : rank a xs (l+1) ≤ rank a xs l) (h2 : word xs (l+1) ∈ a.xs) (h3 : word xs l ∈ a.xs) (h4 : epoch a xs (l+1) = epoch a xs l)
    {tail : List Row} (rest : (W e m a) xs (.p8 k n r l) tail) :
    (W e m a) xs (.p7 k n r l) (smallerTiePath xs l .arm ++ tail) := by
  intro s22 H22 R22_0 R22_1 R22_9 R22_3 R22_5 R22_7 R22_6 R22_2
  have cmpKey := compareKey a xs (l+1) l
  have loc23 := loc (a := a) R22_0 R22_6
  obtain ⟨s23,F23,H23,R23_8,P23,K23⟩ := loadCell ha he H22 (loadIdx 8 6) (by decide) rfl
    8 (by decide) (l+1) h0 (Event.mk.injEq .. |>.mpr ⟨H22.pc,H22.sp,congrArg (fun p => [DataAccess.mk false p 8]) loc23,rfl⟩) rfl rfl (by
      intro perm;rw [← loc23] at perm ⊢
      exact loadIdxStep _ _ _ _ perm)
  have A23_2 := ((K23 2 (by decide) (by decide)).trans R22_2)
  obtain ⟨s24,F24,H24,R24_14,P24,K24⟩ := regStep ha H23 (offsetV 14 8) (by decide) rfl 14 (by decide) (addr (a.table+128*(val xs (l+1))))
    (by
      rw [offsetVStep,A23_2,R23_8,strideV,← BitVec.ofNat_add])
    rfl rfl (quiet e 23) (Event.mk.injEq .. |>.mpr ⟨H23.pc,H23.sp,rfl,rfl⟩)
  have loc25 : get s24 14 + 96 = addr (slot a (val xs (l+1))) := by
    rw [R24_14,show (96 : BitVec 64) = addr 96 from rfl,← BitVec.ofNat_add];rfl
  obtain ⟨s25,F25,H25,R25_14,P25,K25⟩ := loadEpoch ha he H24 (field 14 14 96) (by decide) rfl
    14 (by decide) (l+1) h2 (Event.mk.injEq .. |>.mpr ⟨H24.pc,H24.sp,congrArg (fun p => [DataAccess.mk false p 8]) loc25,rfl⟩) rfl rfl (by
      intro perm;rw [← loc25] at perm ⊢
      exact loadField _ _ _ _ _ perm)
  have A25_2 := ((K25 2 (by decide) (by decide)).trans ((K24 2 (by decide) (by decide)).trans ((K23 2 (by decide) (by decide)).trans R22_2)))
  have A25_7 := ((K25 7 (by decide) (by decide)).trans ((K24 7 (by decide) (by decide)).trans ((K23 7 (by decide) (by decide)).trans R22_7)))
  obtain ⟨s26,F26,H26,R26_15,P26,K26⟩ := regStep ha H25 (offsetV 15 7) (by decide) rfl 15 (by decide) (addr (a.table+128*(val xs l)))
    (by
      rw [offsetVStep,A25_2,A25_7,strideV,← BitVec.ofNat_add])
    rfl rfl (quiet e 25) (Event.mk.injEq .. |>.mpr ⟨H25.pc,H25.sp,rfl,rfl⟩)
  have loc27 : get s26 15 + 96 = addr (slot a (val xs l)) := by
    rw [R26_15,show (96 : BitVec 64) = addr 96 from rfl,← BitVec.ofNat_add];rfl
  obtain ⟨s27,F27,H27,R27_15,P27,K27⟩ := loadEpoch ha he H26 (field 15 15 96) (by decide) rfl
    15 (by decide) l h3 (Event.mk.injEq .. |>.mpr ⟨H26.pc,H26.sp,congrArg (fun p => [DataAccess.mk false p 8]) loc27,rfl⟩) rfl rfl (by
      intro perm;rw [← loc27] at perm ⊢
      exact loadField _ _ _ _ _ perm)
  have A27_14 := ((K27 14 (by decide) (by decide)).trans ((K26 14 (by decide) (by decide)).trans R25_14))
  obtain ⟨s28,F28,H28,C28,K28⟩ := cmpReg ha H27 (cmpRegOp 14 15) (by decide) rfl
    (AddWithCarry64 (addr (epoch a xs (l+1))) (~~~(addr (epoch a xs l))) true).2
    (by unfold cmpRegOp;rw [cmpStep,A27_14,R27_15] <;> rfl) rfl rfl (Event.mk.injEq .. |>.mpr ⟨H27.pc,H27.sp,rfl,rfl⟩)
  have B28 : ConditionHolds .NE s28.pstate = false := by
    rw [C28,condNE]
    apply Bool.eq_iff_iff.mpr
    simp only [Bool.not_eq_true',decide_eq_false_iff_not,Bool.false_eq_true,iff_true,iff_false,← BitVec.toNat_inj,addrVal (epoch_lt _ _ _),addrVal (epoch_lt _ _ _)] <;> omega
  obtain ⟨s29,F29,H29,P29,K29⟩ := takeBranch ha H28 (.bCond .NE 8) (by decide) rfl 29
    (by
      rw [condBranch _ _ .NE _ false B28]
      change s28.setPC (s28.pc + (4)) = _
      rw [H28.pc,pcAt,BitVec.add_assoc] <;> rfl)
    rfl rfl (Event.mk.injEq .. |>.mpr ⟨H28.pc,H28.sp,rfl,rfl⟩)
  have A29_8 := ((K29 8).trans ((K28 8).trans ((K27 8 (by decide) (by decide)).trans ((K26 8 (by decide) (by decide)).trans ((K25 8 (by decide) (by decide)).trans ((K24 8 (by decide) (by decide)).trans R23_8))))))
  have A29_7 := ((K29 7).trans ((K28 7).trans ((K27 7 (by decide) (by decide)).trans ((K26 7 (by decide) (by decide)).trans ((K25 7 (by decide) (by decide)).trans ((K24 7 (by decide) (by decide)).trans ((K23 7 (by decide) (by decide)).trans R22_7)))))))
  obtain ⟨s30,F30,H30,C30,K30⟩ := cmpReg ha H29 (cmpRegOp 8 7) (by decide) rfl
    (AddWithCarry64 (addr (val xs (l+1))) (~~~(addr (val xs l))) true).2
    (by unfold cmpRegOp;rw [cmpStep,A29_8,A29_7] <;> rfl) rfl rfl (Event.mk.injEq .. |>.mpr ⟨H29.pc,H29.sp,rfl,rfl⟩)
  have above : ConditionHolds .HI s30.pstate = false := by
    rw [C30,condHI,addrVal (val_lt _ _),addrVal (val_lt _ _)]
    apply Bool.eq_iff_iff.mpr
    simp only [decide_eq_true_eq,Bool.false_eq_true,iff_true,iff_false] <;> omega
  have A30_5 := ((K30 5).trans ((K29 5).trans ((K28 5).trans ((K27 5 (by decide) (by decide)).trans ((K26 5 (by decide) (by decide)).trans ((K25 5 (by decide) (by decide)).trans ((K24 5 (by decide) (by decide)).trans ((K23 5 (by decide) (by decide)).trans R22_5))))))))
  obtain ⟨s31,F31,H31,R31_5,P31,K31⟩ := regStep ha H30 (pick 5 6) (by decide) rfl 5 (by decide) (addr (l))
    (by
      rw [pickStep,above]
      simp only [Bool.false_eq_true,ite_false,ite_true,A30_5])
    rfl rfl (quiet e 30) (Event.mk.injEq .. |>.mpr ⟨H30.pc,H30.sp,rfl,rfl⟩)
  have A31_7 := ((K31 7 (by decide) (by decide)).trans ((K30 7).trans ((K29 7).trans ((K28 7).trans ((K27 7 (by decide) (by decide)).trans ((K26 7 (by decide) (by decide)).trans ((K25 7 (by decide) (by decide)).trans ((K24 7 (by decide) (by decide)).trans ((K23 7 (by decide) (by decide)).trans R22_7)))))))))
  obtain ⟨s32,F32,H32,R32_7,P32,K32⟩ := regStep ha H31 (pick 7 8) (by decide) rfl 7 (by decide) (addr (val xs l))
    (by
      rw [pickStep,P31,above]
      simp only [Bool.false_eq_true,ite_false,ite_true,A31_7])
    rfl rfl (quiet e 31) (Event.mk.injEq .. |>.mpr ⟨H31.pc,H31.sp,rfl,rfl⟩)
  obtain ⟨f,walk,post⟩ := rest s32 H32
    ((K32 0 (by decide) (by decide)).trans ((K31 0 (by decide) (by decide)).trans ((K30 0).trans ((K29 0).trans ((K28 0).trans ((K27 0 (by decide) (by decide)).trans ((K26 0 (by decide) (by decide)).trans ((K25 0 (by decide) (by decide)).trans ((K24 0 (by decide) (by decide)).trans ((K23 0 (by decide) (by decide)).trans R22_0))))))))))
    ((K32 1 (by decide) (by decide)).trans ((K31 1 (by decide) (by decide)).trans ((K30 1).trans ((K29 1).trans ((K28 1).trans ((K27 1 (by decide) (by decide)).trans ((K26 1 (by decide) (by decide)).trans ((K25 1 (by decide) (by decide)).trans ((K24 1 (by decide) (by decide)).trans ((K23 1 (by decide) (by decide)).trans R22_1))))))))))
    ((K32 9 (by decide) (by decide)).trans ((K31 9 (by decide) (by decide)).trans ((K30 9).trans ((K29 9).trans ((K28 9).trans ((K27 9 (by decide) (by decide)).trans ((K26 9 (by decide) (by decide)).trans ((K25 9 (by decide) (by decide)).trans ((K24 9 (by decide) (by decide)).trans ((K23 9 (by decide) (by decide)).trans R22_9))))))))))
    ((K32 3 (by decide) (by decide)).trans ((K31 3 (by decide) (by decide)).trans ((K30 3).trans ((K29 3).trans ((K28 3).trans ((K27 3 (by decide) (by decide)).trans ((K26 3 (by decide) (by decide)).trans ((K25 3 (by decide) (by decide)).trans ((K24 3 (by decide) (by decide)).trans ((K23 3 (by decide) (by decide)).trans R22_3))))))))))
    ((K32 5 (by decide) (by decide)).trans R31_5)
    R32_7
    ((K32 2 (by decide) (by decide)).trans ((K31 2 (by decide) (by decide)).trans ((K30 2).trans ((K29 2).trans ((K28 2).trans ((K27 2 (by decide) (by decide)).trans ((K26 2 (by decide) (by decide)).trans ((K25 2 (by decide) (by decide)).trans ((K24 2 (by decide) (by decide)).trans ((K23 2 (by decide) (by decide)).trans R22_2))))))))))
  exact ⟨f,F23 _ _ (F24 _ _ (F25 _ _ (F26 _ _ (F27 _ _ (F28 _ _ (F29 _ _ (F30 _ _ (F31 _ _ (F32 _ _ (walk)))))))))),post⟩

private theorem smallerDiff (ha : admitted e m a) (he : Entry m a) {xs : Values} {k n r l : Nat}
    (h0 : l+1 < a.xs.length) (h1 : rank a xs (l+1) ≤ rank a xs l) (h2 : word xs (l+1) ∈ a.xs) (h3 : word xs l ∈ a.xs) (h4 : epoch a xs (l+1) ≠ epoch a xs l)
    {tail : List Row} (rest : (W e m a) xs (.p8 k n r l) tail) :
    (W e m a) xs (.p7 k n r l) (smallerDiffPath xs l .arm ++ tail) := by
  intro s22 H22 R22_0 R22_1 R22_9 R22_3 R22_5 R22_7 R22_6 R22_2
  have cmpKey := compareKey a xs (l+1) l
  have loc23 := loc (a := a) R22_0 R22_6
  obtain ⟨s23,F23,H23,R23_8,P23,K23⟩ := loadCell ha he H22 (loadIdx 8 6) (by decide) rfl
    8 (by decide) (l+1) h0 (Event.mk.injEq .. |>.mpr ⟨H22.pc,H22.sp,congrArg (fun p => [DataAccess.mk false p 8]) loc23,rfl⟩) rfl rfl (by
      intro perm;rw [← loc23] at perm ⊢
      exact loadIdxStep _ _ _ _ perm)
  have A23_2 := ((K23 2 (by decide) (by decide)).trans R22_2)
  obtain ⟨s24,F24,H24,R24_14,P24,K24⟩ := regStep ha H23 (offsetV 14 8) (by decide) rfl 14 (by decide) (addr (a.table+128*(val xs (l+1))))
    (by
      rw [offsetVStep,A23_2,R23_8,strideV,← BitVec.ofNat_add])
    rfl rfl (quiet e 23) (Event.mk.injEq .. |>.mpr ⟨H23.pc,H23.sp,rfl,rfl⟩)
  have loc25 : get s24 14 + 96 = addr (slot a (val xs (l+1))) := by
    rw [R24_14,show (96 : BitVec 64) = addr 96 from rfl,← BitVec.ofNat_add];rfl
  obtain ⟨s25,F25,H25,R25_14,P25,K25⟩ := loadEpoch ha he H24 (field 14 14 96) (by decide) rfl
    14 (by decide) (l+1) h2 (Event.mk.injEq .. |>.mpr ⟨H24.pc,H24.sp,congrArg (fun p => [DataAccess.mk false p 8]) loc25,rfl⟩) rfl rfl (by
      intro perm;rw [← loc25] at perm ⊢
      exact loadField _ _ _ _ _ perm)
  have A25_2 := ((K25 2 (by decide) (by decide)).trans ((K24 2 (by decide) (by decide)).trans ((K23 2 (by decide) (by decide)).trans R22_2)))
  have A25_7 := ((K25 7 (by decide) (by decide)).trans ((K24 7 (by decide) (by decide)).trans ((K23 7 (by decide) (by decide)).trans R22_7)))
  obtain ⟨s26,F26,H26,R26_15,P26,K26⟩ := regStep ha H25 (offsetV 15 7) (by decide) rfl 15 (by decide) (addr (a.table+128*(val xs l)))
    (by
      rw [offsetVStep,A25_2,A25_7,strideV,← BitVec.ofNat_add])
    rfl rfl (quiet e 25) (Event.mk.injEq .. |>.mpr ⟨H25.pc,H25.sp,rfl,rfl⟩)
  have loc27 : get s26 15 + 96 = addr (slot a (val xs l)) := by
    rw [R26_15,show (96 : BitVec 64) = addr 96 from rfl,← BitVec.ofNat_add];rfl
  obtain ⟨s27,F27,H27,R27_15,P27,K27⟩ := loadEpoch ha he H26 (field 15 15 96) (by decide) rfl
    15 (by decide) l h3 (Event.mk.injEq .. |>.mpr ⟨H26.pc,H26.sp,congrArg (fun p => [DataAccess.mk false p 8]) loc27,rfl⟩) rfl rfl (by
      intro perm;rw [← loc27] at perm ⊢
      exact loadField _ _ _ _ _ perm)
  have A27_14 := ((K27 14 (by decide) (by decide)).trans ((K26 14 (by decide) (by decide)).trans R25_14))
  obtain ⟨s28,F28,H28,C28,K28⟩ := cmpReg ha H27 (cmpRegOp 14 15) (by decide) rfl
    (AddWithCarry64 (addr (epoch a xs (l+1))) (~~~(addr (epoch a xs l))) true).2
    (by unfold cmpRegOp;rw [cmpStep,A27_14,R27_15] <;> rfl) rfl rfl (Event.mk.injEq .. |>.mpr ⟨H27.pc,H27.sp,rfl,rfl⟩)
  have B28 : ConditionHolds .NE s28.pstate = true := by
    rw [C28,condNE]
    apply Bool.eq_iff_iff.mpr
    simp only [Bool.not_eq_true',decide_eq_false_iff_not,Bool.false_eq_true,iff_true,iff_false,← BitVec.toNat_inj,addrVal (epoch_lt _ _ _),addrVal (epoch_lt _ _ _)] <;> omega
  obtain ⟨s30,F30,H30,P30,K30⟩ := takeBranch ha H28 (.bCond .NE 8) (by decide) rfl 30
    (by
      rw [condBranch _ _ .NE _ true B28]
      change s28.setPC (s28.pc + (8)) = _
      rw [H28.pc,pcAt,BitVec.add_assoc] <;> rfl)
    rfl rfl (Event.mk.injEq .. |>.mpr ⟨H28.pc,H28.sp,rfl,rfl⟩)
  have C30 := P30.trans C28
  have above : ConditionHolds .HI s30.pstate = false := by
    rw [C30,condHI,addrVal (epoch_lt _ _ _),addrVal (epoch_lt _ _ _)]
    apply Bool.eq_iff_iff.mpr
    simp only [decide_eq_true_eq,Bool.false_eq_true,iff_true,iff_false] <;> omega
  have A30_5 := ((K30 5).trans ((K28 5).trans ((K27 5 (by decide) (by decide)).trans ((K26 5 (by decide) (by decide)).trans ((K25 5 (by decide) (by decide)).trans ((K24 5 (by decide) (by decide)).trans ((K23 5 (by decide) (by decide)).trans R22_5)))))))
  obtain ⟨s31,F31,H31,R31_5,P31,K31⟩ := regStep ha H30 (pick 5 6) (by decide) rfl 5 (by decide) (addr (l))
    (by
      rw [pickStep,above]
      simp only [Bool.false_eq_true,ite_false,ite_true,A30_5])
    rfl rfl (quiet e 30) (Event.mk.injEq .. |>.mpr ⟨H30.pc,H30.sp,rfl,rfl⟩)
  have A31_7 := ((K31 7 (by decide) (by decide)).trans ((K30 7).trans ((K28 7).trans ((K27 7 (by decide) (by decide)).trans ((K26 7 (by decide) (by decide)).trans ((K25 7 (by decide) (by decide)).trans ((K24 7 (by decide) (by decide)).trans ((K23 7 (by decide) (by decide)).trans R22_7))))))))
  obtain ⟨s32,F32,H32,R32_7,P32,K32⟩ := regStep ha H31 (pick 7 8) (by decide) rfl 7 (by decide) (addr (val xs l))
    (by
      rw [pickStep,P31,above]
      simp only [Bool.false_eq_true,ite_false,ite_true,A31_7])
    rfl rfl (quiet e 31) (Event.mk.injEq .. |>.mpr ⟨H31.pc,H31.sp,rfl,rfl⟩)
  obtain ⟨f,walk,post⟩ := rest s32 H32
    ((K32 0 (by decide) (by decide)).trans ((K31 0 (by decide) (by decide)).trans ((K30 0).trans ((K28 0).trans ((K27 0 (by decide) (by decide)).trans ((K26 0 (by decide) (by decide)).trans ((K25 0 (by decide) (by decide)).trans ((K24 0 (by decide) (by decide)).trans ((K23 0 (by decide) (by decide)).trans R22_0)))))))))
    ((K32 1 (by decide) (by decide)).trans ((K31 1 (by decide) (by decide)).trans ((K30 1).trans ((K28 1).trans ((K27 1 (by decide) (by decide)).trans ((K26 1 (by decide) (by decide)).trans ((K25 1 (by decide) (by decide)).trans ((K24 1 (by decide) (by decide)).trans ((K23 1 (by decide) (by decide)).trans R22_1)))))))))
    ((K32 9 (by decide) (by decide)).trans ((K31 9 (by decide) (by decide)).trans ((K30 9).trans ((K28 9).trans ((K27 9 (by decide) (by decide)).trans ((K26 9 (by decide) (by decide)).trans ((K25 9 (by decide) (by decide)).trans ((K24 9 (by decide) (by decide)).trans ((K23 9 (by decide) (by decide)).trans R22_9)))))))))
    ((K32 3 (by decide) (by decide)).trans ((K31 3 (by decide) (by decide)).trans ((K30 3).trans ((K28 3).trans ((K27 3 (by decide) (by decide)).trans ((K26 3 (by decide) (by decide)).trans ((K25 3 (by decide) (by decide)).trans ((K24 3 (by decide) (by decide)).trans ((K23 3 (by decide) (by decide)).trans R22_3)))))))))
    ((K32 5 (by decide) (by decide)).trans R31_5)
    R32_7
    ((K32 2 (by decide) (by decide)).trans ((K31 2 (by decide) (by decide)).trans ((K30 2).trans ((K28 2).trans ((K27 2 (by decide) (by decide)).trans ((K26 2 (by decide) (by decide)).trans ((K25 2 (by decide) (by decide)).trans ((K24 2 (by decide) (by decide)).trans ((K23 2 (by decide) (by decide)).trans R22_2)))))))))
  exact ⟨f,F23 _ _ (F24 _ _ (F25 _ _ (F26 _ _ (F27 _ _ (F28 _ _ (F30 _ _ (F31 _ _ (F32 _ _ (walk))))))))),post⟩

private theorem inOrderTie (ha : admitted e m a) (he : Entry m a) {xs : Values} {k n r c : Nat}
    (h0 : r < a.xs.length) (h1 : rank a xs c ≤ rank a xs r) (h2 : word xs r ∈ a.xs) (h3 : word xs c ∈ a.xs) (h4 : epoch a xs r = epoch a xs c)
    {tail : List Row} (rest : (W e m a) xs (.p10 k n) tail) :
    (W e m a) xs (.p8 k n r c) (inOrderTiePath xs r c .arm ++ tail) := by
  intro s32 H32 R32_0 R32_1 R32_9 R32_3 R32_5 R32_7 R32_2
  have cmpKey := compareKey a xs c r
  have loc33 := loc (a := a) R32_0 R32_3
  obtain ⟨s33,F33,H33,R33_8,P33,K33⟩ := loadCell ha he H32 (loadIdx 8 3) (by decide) rfl
    8 (by decide) r h0 (Event.mk.injEq .. |>.mpr ⟨H32.pc,H32.sp,congrArg (fun p => [DataAccess.mk false p 8]) loc33,rfl⟩) rfl rfl (by
      intro perm;rw [← loc33] at perm ⊢
      exact loadIdxStep _ _ _ _ perm)
  have A33_2 := ((K33 2 (by decide) (by decide)).trans R32_2)
  obtain ⟨s34,F34,H34,R34_14,P34,K34⟩ := regStep ha H33 (offsetV 14 8) (by decide) rfl 14 (by decide) (addr (a.table+128*(val xs r)))
    (by
      rw [offsetVStep,A33_2,R33_8,strideV,← BitVec.ofNat_add])
    rfl rfl (quiet e 33) (Event.mk.injEq .. |>.mpr ⟨H33.pc,H33.sp,rfl,rfl⟩)
  have loc35 : get s34 14 + 96 = addr (slot a (val xs r)) := by
    rw [R34_14,show (96 : BitVec 64) = addr 96 from rfl,← BitVec.ofNat_add];rfl
  obtain ⟨s35,F35,H35,R35_14,P35,K35⟩ := loadEpoch ha he H34 (field 14 14 96) (by decide) rfl
    14 (by decide) r h2 (Event.mk.injEq .. |>.mpr ⟨H34.pc,H34.sp,congrArg (fun p => [DataAccess.mk false p 8]) loc35,rfl⟩) rfl rfl (by
      intro perm;rw [← loc35] at perm ⊢
      exact loadField _ _ _ _ _ perm)
  have A35_2 := ((K35 2 (by decide) (by decide)).trans ((K34 2 (by decide) (by decide)).trans ((K33 2 (by decide) (by decide)).trans R32_2)))
  have A35_7 := ((K35 7 (by decide) (by decide)).trans ((K34 7 (by decide) (by decide)).trans ((K33 7 (by decide) (by decide)).trans R32_7)))
  obtain ⟨s36,F36,H36,R36_15,P36,K36⟩ := regStep ha H35 (offsetV 15 7) (by decide) rfl 15 (by decide) (addr (a.table+128*(val xs c)))
    (by
      rw [offsetVStep,A35_2,A35_7,strideV,← BitVec.ofNat_add])
    rfl rfl (quiet e 35) (Event.mk.injEq .. |>.mpr ⟨H35.pc,H35.sp,rfl,rfl⟩)
  have loc37 : get s36 15 + 96 = addr (slot a (val xs c)) := by
    rw [R36_15,show (96 : BitVec 64) = addr 96 from rfl,← BitVec.ofNat_add];rfl
  obtain ⟨s37,F37,H37,R37_15,P37,K37⟩ := loadEpoch ha he H36 (field 15 15 96) (by decide) rfl
    15 (by decide) c h3 (Event.mk.injEq .. |>.mpr ⟨H36.pc,H36.sp,congrArg (fun p => [DataAccess.mk false p 8]) loc37,rfl⟩) rfl rfl (by
      intro perm;rw [← loc37] at perm ⊢
      exact loadField _ _ _ _ _ perm)
  have A37_14 := ((K37 14 (by decide) (by decide)).trans ((K36 14 (by decide) (by decide)).trans R35_14))
  obtain ⟨s38,F38,H38,C38,K38⟩ := cmpReg ha H37 (cmpRegOp 14 15) (by decide) rfl
    (AddWithCarry64 (addr (epoch a xs r)) (~~~(addr (epoch a xs c))) true).2
    (by unfold cmpRegOp;rw [cmpStep,A37_14,R37_15] <;> rfl) rfl rfl (Event.mk.injEq .. |>.mpr ⟨H37.pc,H37.sp,rfl,rfl⟩)
  have B38 : ConditionHolds .NE s38.pstate = false := by
    rw [C38,condNE]
    apply Bool.eq_iff_iff.mpr
    simp only [Bool.not_eq_true',decide_eq_false_iff_not,Bool.false_eq_true,iff_true,iff_false,← BitVec.toNat_inj,addrVal (epoch_lt _ _ _),addrVal (epoch_lt _ _ _)] <;> omega
  obtain ⟨s39,F39,H39,P39,K39⟩ := takeBranch ha H38 (.bCond .NE 8) (by decide) rfl 39
    (by
      rw [condBranch _ _ .NE _ false B38]
      change s38.setPC (s38.pc + (4)) = _
      rw [H38.pc,pcAt,BitVec.add_assoc] <;> rfl)
    rfl rfl (Event.mk.injEq .. |>.mpr ⟨H38.pc,H38.sp,rfl,rfl⟩)
  have A39_8 := ((K39 8).trans ((K38 8).trans ((K37 8 (by decide) (by decide)).trans ((K36 8 (by decide) (by decide)).trans ((K35 8 (by decide) (by decide)).trans ((K34 8 (by decide) (by decide)).trans R33_8))))))
  have A39_7 := ((K39 7).trans ((K38 7).trans ((K37 7 (by decide) (by decide)).trans ((K36 7 (by decide) (by decide)).trans ((K35 7 (by decide) (by decide)).trans ((K34 7 (by decide) (by decide)).trans ((K33 7 (by decide) (by decide)).trans R32_7)))))))
  obtain ⟨s40,F40,H40,C40,K40⟩ := cmpReg ha H39 (cmpRegOp 8 7) (by decide) rfl
    (AddWithCarry64 (addr (val xs r)) (~~~(addr (val xs c))) true).2
    (by unfold cmpRegOp;rw [cmpStep,A39_8,A39_7] <;> rfl) rfl rfl (Event.mk.injEq .. |>.mpr ⟨H39.pc,H39.sp,rfl,rfl⟩)
  have B40 : ConditionHolds .CS s40.pstate = true := by
    rw [C40,condCS]
    apply Bool.eq_iff_iff.mpr
    simp only [decide_eq_true_eq,BitVec.lt_def,Bool.false_eq_true,iff_true,iff_false,
      addrVal (val_lt xs r), addrVal (val_lt xs c)] <;> omega
  obtain ⟨s41,F41,H41,P41,K41⟩ := takeBranch ha H40 (.bCond .CS 20) (by decide) rfl 45
    (by
      rw [condBranch _ _ .CS _ true B40]
      change s40.setPC (s40.pc + (20)) = _
      rw [H40.pc,pcAt,BitVec.add_assoc] <;> rfl)
    rfl rfl (Event.mk.injEq .. |>.mpr ⟨H40.pc,H40.sp,rfl,rfl⟩)
  obtain ⟨f,walk,post⟩ := rest s41 H41
    ((K41 0).trans ((K40 0).trans ((K39 0).trans ((K38 0).trans ((K37 0 (by decide) (by decide)).trans ((K36 0 (by decide) (by decide)).trans ((K35 0 (by decide) (by decide)).trans ((K34 0 (by decide) (by decide)).trans ((K33 0 (by decide) (by decide)).trans R32_0)))))))))
    ((K41 1).trans ((K40 1).trans ((K39 1).trans ((K38 1).trans ((K37 1 (by decide) (by decide)).trans ((K36 1 (by decide) (by decide)).trans ((K35 1 (by decide) (by decide)).trans ((K34 1 (by decide) (by decide)).trans ((K33 1 (by decide) (by decide)).trans R32_1)))))))))
    ((K41 9).trans ((K40 9).trans ((K39 9).trans ((K38 9).trans ((K37 9 (by decide) (by decide)).trans ((K36 9 (by decide) (by decide)).trans ((K35 9 (by decide) (by decide)).trans ((K34 9 (by decide) (by decide)).trans ((K33 9 (by decide) (by decide)).trans R32_9)))))))))
    ((K41 2).trans ((K40 2).trans ((K39 2).trans ((K38 2).trans ((K37 2 (by decide) (by decide)).trans ((K36 2 (by decide) (by decide)).trans ((K35 2 (by decide) (by decide)).trans ((K34 2 (by decide) (by decide)).trans ((K33 2 (by decide) (by decide)).trans R32_2)))))))))
  exact ⟨f,F33 _ _ (F34 _ _ (F35 _ _ (F36 _ _ (F37 _ _ (F38 _ _ (F39 _ _ (F40 _ _ (F41 _ _ (walk))))))))),post⟩

private theorem inOrderDiff (ha : admitted e m a) (he : Entry m a) {xs : Values} {k n r c : Nat}
    (h0 : r < a.xs.length) (h1 : rank a xs c ≤ rank a xs r) (h2 : word xs r ∈ a.xs) (h3 : word xs c ∈ a.xs) (h4 : epoch a xs r ≠ epoch a xs c)
    {tail : List Row} (rest : (W e m a) xs (.p10 k n) tail) :
    (W e m a) xs (.p8 k n r c) (inOrderDiffPath xs r c .arm ++ tail) := by
  intro s32 H32 R32_0 R32_1 R32_9 R32_3 R32_5 R32_7 R32_2
  have cmpKey := compareKey a xs c r
  have loc33 := loc (a := a) R32_0 R32_3
  obtain ⟨s33,F33,H33,R33_8,P33,K33⟩ := loadCell ha he H32 (loadIdx 8 3) (by decide) rfl
    8 (by decide) r h0 (Event.mk.injEq .. |>.mpr ⟨H32.pc,H32.sp,congrArg (fun p => [DataAccess.mk false p 8]) loc33,rfl⟩) rfl rfl (by
      intro perm;rw [← loc33] at perm ⊢
      exact loadIdxStep _ _ _ _ perm)
  have A33_2 := ((K33 2 (by decide) (by decide)).trans R32_2)
  obtain ⟨s34,F34,H34,R34_14,P34,K34⟩ := regStep ha H33 (offsetV 14 8) (by decide) rfl 14 (by decide) (addr (a.table+128*(val xs r)))
    (by
      rw [offsetVStep,A33_2,R33_8,strideV,← BitVec.ofNat_add])
    rfl rfl (quiet e 33) (Event.mk.injEq .. |>.mpr ⟨H33.pc,H33.sp,rfl,rfl⟩)
  have loc35 : get s34 14 + 96 = addr (slot a (val xs r)) := by
    rw [R34_14,show (96 : BitVec 64) = addr 96 from rfl,← BitVec.ofNat_add];rfl
  obtain ⟨s35,F35,H35,R35_14,P35,K35⟩ := loadEpoch ha he H34 (field 14 14 96) (by decide) rfl
    14 (by decide) r h2 (Event.mk.injEq .. |>.mpr ⟨H34.pc,H34.sp,congrArg (fun p => [DataAccess.mk false p 8]) loc35,rfl⟩) rfl rfl (by
      intro perm;rw [← loc35] at perm ⊢
      exact loadField _ _ _ _ _ perm)
  have A35_2 := ((K35 2 (by decide) (by decide)).trans ((K34 2 (by decide) (by decide)).trans ((K33 2 (by decide) (by decide)).trans R32_2)))
  have A35_7 := ((K35 7 (by decide) (by decide)).trans ((K34 7 (by decide) (by decide)).trans ((K33 7 (by decide) (by decide)).trans R32_7)))
  obtain ⟨s36,F36,H36,R36_15,P36,K36⟩ := regStep ha H35 (offsetV 15 7) (by decide) rfl 15 (by decide) (addr (a.table+128*(val xs c)))
    (by
      rw [offsetVStep,A35_2,A35_7,strideV,← BitVec.ofNat_add])
    rfl rfl (quiet e 35) (Event.mk.injEq .. |>.mpr ⟨H35.pc,H35.sp,rfl,rfl⟩)
  have loc37 : get s36 15 + 96 = addr (slot a (val xs c)) := by
    rw [R36_15,show (96 : BitVec 64) = addr 96 from rfl,← BitVec.ofNat_add];rfl
  obtain ⟨s37,F37,H37,R37_15,P37,K37⟩ := loadEpoch ha he H36 (field 15 15 96) (by decide) rfl
    15 (by decide) c h3 (Event.mk.injEq .. |>.mpr ⟨H36.pc,H36.sp,congrArg (fun p => [DataAccess.mk false p 8]) loc37,rfl⟩) rfl rfl (by
      intro perm;rw [← loc37] at perm ⊢
      exact loadField _ _ _ _ _ perm)
  have A37_14 := ((K37 14 (by decide) (by decide)).trans ((K36 14 (by decide) (by decide)).trans R35_14))
  obtain ⟨s38,F38,H38,C38,K38⟩ := cmpReg ha H37 (cmpRegOp 14 15) (by decide) rfl
    (AddWithCarry64 (addr (epoch a xs r)) (~~~(addr (epoch a xs c))) true).2
    (by unfold cmpRegOp;rw [cmpStep,A37_14,R37_15] <;> rfl) rfl rfl (Event.mk.injEq .. |>.mpr ⟨H37.pc,H37.sp,rfl,rfl⟩)
  have B38 : ConditionHolds .NE s38.pstate = true := by
    rw [C38,condNE]
    apply Bool.eq_iff_iff.mpr
    simp only [Bool.not_eq_true',decide_eq_false_iff_not,Bool.false_eq_true,iff_true,iff_false,← BitVec.toNat_inj,addrVal (epoch_lt _ _ _),addrVal (epoch_lt _ _ _)] <;> omega
  obtain ⟨s40,F40,H40,P40,K40⟩ := takeBranch ha H38 (.bCond .NE 8) (by decide) rfl 40
    (by
      rw [condBranch _ _ .NE _ true B38]
      change s38.setPC (s38.pc + (8)) = _
      rw [H38.pc,pcAt,BitVec.add_assoc] <;> rfl)
    rfl rfl (Event.mk.injEq .. |>.mpr ⟨H38.pc,H38.sp,rfl,rfl⟩)
  have C40 := P40.trans C38
  have B40 : ConditionHolds .CS s40.pstate = true := by
    rw [C40,condCS]
    apply Bool.eq_iff_iff.mpr
    simp only [decide_eq_true_eq,BitVec.lt_def,Bool.false_eq_true,iff_true,iff_false,
      addrVal (epoch_lt _ _ r), addrVal (epoch_lt _ _ c)] <;> omega
  obtain ⟨s41,F41,H41,P41,K41⟩ := takeBranch ha H40 (.bCond .CS 20) (by decide) rfl 45
    (by
      rw [condBranch _ _ .CS _ true B40]
      change s40.setPC (s40.pc + (20)) = _
      rw [H40.pc,pcAt,BitVec.add_assoc] <;> rfl)
    rfl rfl (Event.mk.injEq .. |>.mpr ⟨H40.pc,H40.sp,rfl,rfl⟩)
  obtain ⟨f,walk,post⟩ := rest s41 H41
    ((K41 0).trans ((K40 0).trans ((K38 0).trans ((K37 0 (by decide) (by decide)).trans ((K36 0 (by decide) (by decide)).trans ((K35 0 (by decide) (by decide)).trans ((K34 0 (by decide) (by decide)).trans ((K33 0 (by decide) (by decide)).trans R32_0))))))))
    ((K41 1).trans ((K40 1).trans ((K38 1).trans ((K37 1 (by decide) (by decide)).trans ((K36 1 (by decide) (by decide)).trans ((K35 1 (by decide) (by decide)).trans ((K34 1 (by decide) (by decide)).trans ((K33 1 (by decide) (by decide)).trans R32_1))))))))
    ((K41 9).trans ((K40 9).trans ((K38 9).trans ((K37 9 (by decide) (by decide)).trans ((K36 9 (by decide) (by decide)).trans ((K35 9 (by decide) (by decide)).trans ((K34 9 (by decide) (by decide)).trans ((K33 9 (by decide) (by decide)).trans R32_9))))))))
    ((K41 2).trans ((K40 2).trans ((K38 2).trans ((K37 2 (by decide) (by decide)).trans ((K36 2 (by decide) (by decide)).trans ((K35 2 (by decide) (by decide)).trans ((K34 2 (by decide) (by decide)).trans ((K33 2 (by decide) (by decide)).trans R32_2))))))))
  exact ⟨f,F33 _ _ (F34 _ _ (F35 _ _ (F36 _ _ (F37 _ _ (F38 _ _ (F40 _ _ (F41 _ _ (walk)))))))),post⟩

private theorem needsSwapTie (ha : admitted e m a) (he : Entry m a) {xs : Values} {k n r c : Nat}
    (h0 : r < a.xs.length) (h1 : rank a xs r < rank a xs c) (h2 : word xs r ∈ a.xs) (h3 : word xs c ∈ a.xs) (h4 : epoch a xs r = epoch a xs c)
    {tail : List Row} (rest : (W e m a) xs (.p9 k n r c) tail) :
    (W e m a) xs (.p8 k n r c) (needsSwapTiePath xs r c .arm ++ tail) := by
  intro s32 H32 R32_0 R32_1 R32_9 R32_3 R32_5 R32_7 R32_2
  have cmpKey := compareKey a xs c r
  have loc33 := loc (a := a) R32_0 R32_3
  obtain ⟨s33,F33,H33,R33_8,P33,K33⟩ := loadCell ha he H32 (loadIdx 8 3) (by decide) rfl
    8 (by decide) r h0 (Event.mk.injEq .. |>.mpr ⟨H32.pc,H32.sp,congrArg (fun p => [DataAccess.mk false p 8]) loc33,rfl⟩) rfl rfl (by
      intro perm;rw [← loc33] at perm ⊢
      exact loadIdxStep _ _ _ _ perm)
  have A33_2 := ((K33 2 (by decide) (by decide)).trans R32_2)
  obtain ⟨s34,F34,H34,R34_14,P34,K34⟩ := regStep ha H33 (offsetV 14 8) (by decide) rfl 14 (by decide) (addr (a.table+128*(val xs r)))
    (by
      rw [offsetVStep,A33_2,R33_8,strideV,← BitVec.ofNat_add])
    rfl rfl (quiet e 33) (Event.mk.injEq .. |>.mpr ⟨H33.pc,H33.sp,rfl,rfl⟩)
  have loc35 : get s34 14 + 96 = addr (slot a (val xs r)) := by
    rw [R34_14,show (96 : BitVec 64) = addr 96 from rfl,← BitVec.ofNat_add];rfl
  obtain ⟨s35,F35,H35,R35_14,P35,K35⟩ := loadEpoch ha he H34 (field 14 14 96) (by decide) rfl
    14 (by decide) r h2 (Event.mk.injEq .. |>.mpr ⟨H34.pc,H34.sp,congrArg (fun p => [DataAccess.mk false p 8]) loc35,rfl⟩) rfl rfl (by
      intro perm;rw [← loc35] at perm ⊢
      exact loadField _ _ _ _ _ perm)
  have A35_2 := ((K35 2 (by decide) (by decide)).trans ((K34 2 (by decide) (by decide)).trans ((K33 2 (by decide) (by decide)).trans R32_2)))
  have A35_7 := ((K35 7 (by decide) (by decide)).trans ((K34 7 (by decide) (by decide)).trans ((K33 7 (by decide) (by decide)).trans R32_7)))
  obtain ⟨s36,F36,H36,R36_15,P36,K36⟩ := regStep ha H35 (offsetV 15 7) (by decide) rfl 15 (by decide) (addr (a.table+128*(val xs c)))
    (by
      rw [offsetVStep,A35_2,A35_7,strideV,← BitVec.ofNat_add])
    rfl rfl (quiet e 35) (Event.mk.injEq .. |>.mpr ⟨H35.pc,H35.sp,rfl,rfl⟩)
  have loc37 : get s36 15 + 96 = addr (slot a (val xs c)) := by
    rw [R36_15,show (96 : BitVec 64) = addr 96 from rfl,← BitVec.ofNat_add];rfl
  obtain ⟨s37,F37,H37,R37_15,P37,K37⟩ := loadEpoch ha he H36 (field 15 15 96) (by decide) rfl
    15 (by decide) c h3 (Event.mk.injEq .. |>.mpr ⟨H36.pc,H36.sp,congrArg (fun p => [DataAccess.mk false p 8]) loc37,rfl⟩) rfl rfl (by
      intro perm;rw [← loc37] at perm ⊢
      exact loadField _ _ _ _ _ perm)
  have A37_14 := ((K37 14 (by decide) (by decide)).trans ((K36 14 (by decide) (by decide)).trans R35_14))
  obtain ⟨s38,F38,H38,C38,K38⟩ := cmpReg ha H37 (cmpRegOp 14 15) (by decide) rfl
    (AddWithCarry64 (addr (epoch a xs r)) (~~~(addr (epoch a xs c))) true).2
    (by unfold cmpRegOp;rw [cmpStep,A37_14,R37_15] <;> rfl) rfl rfl (Event.mk.injEq .. |>.mpr ⟨H37.pc,H37.sp,rfl,rfl⟩)
  have B38 : ConditionHolds .NE s38.pstate = false := by
    rw [C38,condNE]
    apply Bool.eq_iff_iff.mpr
    simp only [Bool.not_eq_true',decide_eq_false_iff_not,Bool.false_eq_true,iff_true,iff_false,← BitVec.toNat_inj,addrVal (epoch_lt _ _ _),addrVal (epoch_lt _ _ _)] <;> omega
  obtain ⟨s39,F39,H39,P39,K39⟩ := takeBranch ha H38 (.bCond .NE 8) (by decide) rfl 39
    (by
      rw [condBranch _ _ .NE _ false B38]
      change s38.setPC (s38.pc + (4)) = _
      rw [H38.pc,pcAt,BitVec.add_assoc] <;> rfl)
    rfl rfl (Event.mk.injEq .. |>.mpr ⟨H38.pc,H38.sp,rfl,rfl⟩)
  have A39_8 := ((K39 8).trans ((K38 8).trans ((K37 8 (by decide) (by decide)).trans ((K36 8 (by decide) (by decide)).trans ((K35 8 (by decide) (by decide)).trans ((K34 8 (by decide) (by decide)).trans R33_8))))))
  have A39_7 := ((K39 7).trans ((K38 7).trans ((K37 7 (by decide) (by decide)).trans ((K36 7 (by decide) (by decide)).trans ((K35 7 (by decide) (by decide)).trans ((K34 7 (by decide) (by decide)).trans ((K33 7 (by decide) (by decide)).trans R32_7)))))))
  obtain ⟨s40,F40,H40,C40,K40⟩ := cmpReg ha H39 (cmpRegOp 8 7) (by decide) rfl
    (AddWithCarry64 (addr (val xs r)) (~~~(addr (val xs c))) true).2
    (by unfold cmpRegOp;rw [cmpStep,A39_8,A39_7] <;> rfl) rfl rfl (Event.mk.injEq .. |>.mpr ⟨H39.pc,H39.sp,rfl,rfl⟩)
  have B40 : ConditionHolds .CS s40.pstate = false := by
    rw [C40,condCS]
    apply Bool.eq_iff_iff.mpr
    simp only [decide_eq_true_eq,BitVec.lt_def,Bool.false_eq_true,iff_true,iff_false,
      addrVal (val_lt xs r), addrVal (val_lt xs c)] <;> omega
  obtain ⟨s41,F41,H41,P41,K41⟩ := takeBranch ha H40 (.bCond .CS 20) (by decide) rfl 41
    (by
      rw [condBranch _ _ .CS _ false B40]
      change s40.setPC (s40.pc + (4)) = _
      rw [H40.pc,pcAt,BitVec.add_assoc] <;> rfl)
    rfl rfl (Event.mk.injEq .. |>.mpr ⟨H40.pc,H40.sp,rfl,rfl⟩)
  obtain ⟨f,walk,post⟩ := rest s41 H41
    ((K41 0).trans ((K40 0).trans ((K39 0).trans ((K38 0).trans ((K37 0 (by decide) (by decide)).trans ((K36 0 (by decide) (by decide)).trans ((K35 0 (by decide) (by decide)).trans ((K34 0 (by decide) (by decide)).trans ((K33 0 (by decide) (by decide)).trans R32_0)))))))))
    ((K41 1).trans ((K40 1).trans ((K39 1).trans ((K38 1).trans ((K37 1 (by decide) (by decide)).trans ((K36 1 (by decide) (by decide)).trans ((K35 1 (by decide) (by decide)).trans ((K34 1 (by decide) (by decide)).trans ((K33 1 (by decide) (by decide)).trans R32_1)))))))))
    ((K41 9).trans ((K40 9).trans ((K39 9).trans ((K38 9).trans ((K37 9 (by decide) (by decide)).trans ((K36 9 (by decide) (by decide)).trans ((K35 9 (by decide) (by decide)).trans ((K34 9 (by decide) (by decide)).trans ((K33 9 (by decide) (by decide)).trans R32_9)))))))))
    ((K41 3).trans ((K40 3).trans ((K39 3).trans ((K38 3).trans ((K37 3 (by decide) (by decide)).trans ((K36 3 (by decide) (by decide)).trans ((K35 3 (by decide) (by decide)).trans ((K34 3 (by decide) (by decide)).trans ((K33 3 (by decide) (by decide)).trans R32_3)))))))))
    ((K41 5).trans ((K40 5).trans ((K39 5).trans ((K38 5).trans ((K37 5 (by decide) (by decide)).trans ((K36 5 (by decide) (by decide)).trans ((K35 5 (by decide) (by decide)).trans ((K34 5 (by decide) (by decide)).trans ((K33 5 (by decide) (by decide)).trans R32_5)))))))))
    ((K41 7).trans ((K40 7).trans ((K39 7).trans ((K38 7).trans ((K37 7 (by decide) (by decide)).trans ((K36 7 (by decide) (by decide)).trans ((K35 7 (by decide) (by decide)).trans ((K34 7 (by decide) (by decide)).trans ((K33 7 (by decide) (by decide)).trans R32_7)))))))))
    ((K41 8).trans ((K40 8).trans ((K39 8).trans ((K38 8).trans ((K37 8 (by decide) (by decide)).trans ((K36 8 (by decide) (by decide)).trans ((K35 8 (by decide) (by decide)).trans ((K34 8 (by decide) (by decide)).trans R33_8))))))))
    ((K41 2).trans ((K40 2).trans ((K39 2).trans ((K38 2).trans ((K37 2 (by decide) (by decide)).trans ((K36 2 (by decide) (by decide)).trans ((K35 2 (by decide) (by decide)).trans ((K34 2 (by decide) (by decide)).trans ((K33 2 (by decide) (by decide)).trans R32_2)))))))))
  exact ⟨f,F33 _ _ (F34 _ _ (F35 _ _ (F36 _ _ (F37 _ _ (F38 _ _ (F39 _ _ (F40 _ _ (F41 _ _ (walk))))))))),post⟩

private theorem needsSwapDiff (ha : admitted e m a) (he : Entry m a) {xs : Values} {k n r c : Nat}
    (h0 : r < a.xs.length) (h1 : rank a xs r < rank a xs c) (h2 : word xs r ∈ a.xs) (h3 : word xs c ∈ a.xs) (h4 : epoch a xs r ≠ epoch a xs c)
    {tail : List Row} (rest : (W e m a) xs (.p9 k n r c) tail) :
    (W e m a) xs (.p8 k n r c) (needsSwapDiffPath xs r c .arm ++ tail) := by
  intro s32 H32 R32_0 R32_1 R32_9 R32_3 R32_5 R32_7 R32_2
  have cmpKey := compareKey a xs c r
  have loc33 := loc (a := a) R32_0 R32_3
  obtain ⟨s33,F33,H33,R33_8,P33,K33⟩ := loadCell ha he H32 (loadIdx 8 3) (by decide) rfl
    8 (by decide) r h0 (Event.mk.injEq .. |>.mpr ⟨H32.pc,H32.sp,congrArg (fun p => [DataAccess.mk false p 8]) loc33,rfl⟩) rfl rfl (by
      intro perm;rw [← loc33] at perm ⊢
      exact loadIdxStep _ _ _ _ perm)
  have A33_2 := ((K33 2 (by decide) (by decide)).trans R32_2)
  obtain ⟨s34,F34,H34,R34_14,P34,K34⟩ := regStep ha H33 (offsetV 14 8) (by decide) rfl 14 (by decide) (addr (a.table+128*(val xs r)))
    (by
      rw [offsetVStep,A33_2,R33_8,strideV,← BitVec.ofNat_add])
    rfl rfl (quiet e 33) (Event.mk.injEq .. |>.mpr ⟨H33.pc,H33.sp,rfl,rfl⟩)
  have loc35 : get s34 14 + 96 = addr (slot a (val xs r)) := by
    rw [R34_14,show (96 : BitVec 64) = addr 96 from rfl,← BitVec.ofNat_add];rfl
  obtain ⟨s35,F35,H35,R35_14,P35,K35⟩ := loadEpoch ha he H34 (field 14 14 96) (by decide) rfl
    14 (by decide) r h2 (Event.mk.injEq .. |>.mpr ⟨H34.pc,H34.sp,congrArg (fun p => [DataAccess.mk false p 8]) loc35,rfl⟩) rfl rfl (by
      intro perm;rw [← loc35] at perm ⊢
      exact loadField _ _ _ _ _ perm)
  have A35_2 := ((K35 2 (by decide) (by decide)).trans ((K34 2 (by decide) (by decide)).trans ((K33 2 (by decide) (by decide)).trans R32_2)))
  have A35_7 := ((K35 7 (by decide) (by decide)).trans ((K34 7 (by decide) (by decide)).trans ((K33 7 (by decide) (by decide)).trans R32_7)))
  obtain ⟨s36,F36,H36,R36_15,P36,K36⟩ := regStep ha H35 (offsetV 15 7) (by decide) rfl 15 (by decide) (addr (a.table+128*(val xs c)))
    (by
      rw [offsetVStep,A35_2,A35_7,strideV,← BitVec.ofNat_add])
    rfl rfl (quiet e 35) (Event.mk.injEq .. |>.mpr ⟨H35.pc,H35.sp,rfl,rfl⟩)
  have loc37 : get s36 15 + 96 = addr (slot a (val xs c)) := by
    rw [R36_15,show (96 : BitVec 64) = addr 96 from rfl,← BitVec.ofNat_add];rfl
  obtain ⟨s37,F37,H37,R37_15,P37,K37⟩ := loadEpoch ha he H36 (field 15 15 96) (by decide) rfl
    15 (by decide) c h3 (Event.mk.injEq .. |>.mpr ⟨H36.pc,H36.sp,congrArg (fun p => [DataAccess.mk false p 8]) loc37,rfl⟩) rfl rfl (by
      intro perm;rw [← loc37] at perm ⊢
      exact loadField _ _ _ _ _ perm)
  have A37_14 := ((K37 14 (by decide) (by decide)).trans ((K36 14 (by decide) (by decide)).trans R35_14))
  obtain ⟨s38,F38,H38,C38,K38⟩ := cmpReg ha H37 (cmpRegOp 14 15) (by decide) rfl
    (AddWithCarry64 (addr (epoch a xs r)) (~~~(addr (epoch a xs c))) true).2
    (by unfold cmpRegOp;rw [cmpStep,A37_14,R37_15] <;> rfl) rfl rfl (Event.mk.injEq .. |>.mpr ⟨H37.pc,H37.sp,rfl,rfl⟩)
  have B38 : ConditionHolds .NE s38.pstate = true := by
    rw [C38,condNE]
    apply Bool.eq_iff_iff.mpr
    simp only [Bool.not_eq_true',decide_eq_false_iff_not,Bool.false_eq_true,iff_true,iff_false,← BitVec.toNat_inj,addrVal (epoch_lt _ _ _),addrVal (epoch_lt _ _ _)] <;> omega
  obtain ⟨s40,F40,H40,P40,K40⟩ := takeBranch ha H38 (.bCond .NE 8) (by decide) rfl 40
    (by
      rw [condBranch _ _ .NE _ true B38]
      change s38.setPC (s38.pc + (8)) = _
      rw [H38.pc,pcAt,BitVec.add_assoc] <;> rfl)
    rfl rfl (Event.mk.injEq .. |>.mpr ⟨H38.pc,H38.sp,rfl,rfl⟩)
  have C40 := P40.trans C38
  have B40 : ConditionHolds .CS s40.pstate = false := by
    rw [C40,condCS]
    apply Bool.eq_iff_iff.mpr
    simp only [decide_eq_true_eq,BitVec.lt_def,Bool.false_eq_true,iff_true,iff_false,
      addrVal (epoch_lt _ _ r), addrVal (epoch_lt _ _ c)] <;> omega
  obtain ⟨s41,F41,H41,P41,K41⟩ := takeBranch ha H40 (.bCond .CS 20) (by decide) rfl 41
    (by
      rw [condBranch _ _ .CS _ false B40]
      change s40.setPC (s40.pc + (4)) = _
      rw [H40.pc,pcAt,BitVec.add_assoc] <;> rfl)
    rfl rfl (Event.mk.injEq .. |>.mpr ⟨H40.pc,H40.sp,rfl,rfl⟩)
  obtain ⟨f,walk,post⟩ := rest s41 H41
    ((K41 0).trans ((K40 0).trans ((K38 0).trans ((K37 0 (by decide) (by decide)).trans ((K36 0 (by decide) (by decide)).trans ((K35 0 (by decide) (by decide)).trans ((K34 0 (by decide) (by decide)).trans ((K33 0 (by decide) (by decide)).trans R32_0))))))))
    ((K41 1).trans ((K40 1).trans ((K38 1).trans ((K37 1 (by decide) (by decide)).trans ((K36 1 (by decide) (by decide)).trans ((K35 1 (by decide) (by decide)).trans ((K34 1 (by decide) (by decide)).trans ((K33 1 (by decide) (by decide)).trans R32_1))))))))
    ((K41 9).trans ((K40 9).trans ((K38 9).trans ((K37 9 (by decide) (by decide)).trans ((K36 9 (by decide) (by decide)).trans ((K35 9 (by decide) (by decide)).trans ((K34 9 (by decide) (by decide)).trans ((K33 9 (by decide) (by decide)).trans R32_9))))))))
    ((K41 3).trans ((K40 3).trans ((K38 3).trans ((K37 3 (by decide) (by decide)).trans ((K36 3 (by decide) (by decide)).trans ((K35 3 (by decide) (by decide)).trans ((K34 3 (by decide) (by decide)).trans ((K33 3 (by decide) (by decide)).trans R32_3))))))))
    ((K41 5).trans ((K40 5).trans ((K38 5).trans ((K37 5 (by decide) (by decide)).trans ((K36 5 (by decide) (by decide)).trans ((K35 5 (by decide) (by decide)).trans ((K34 5 (by decide) (by decide)).trans ((K33 5 (by decide) (by decide)).trans R32_5))))))))
    ((K41 7).trans ((K40 7).trans ((K38 7).trans ((K37 7 (by decide) (by decide)).trans ((K36 7 (by decide) (by decide)).trans ((K35 7 (by decide) (by decide)).trans ((K34 7 (by decide) (by decide)).trans ((K33 7 (by decide) (by decide)).trans R32_7))))))))
    ((K41 8).trans ((K40 8).trans ((K38 8).trans ((K37 8 (by decide) (by decide)).trans ((K36 8 (by decide) (by decide)).trans ((K35 8 (by decide) (by decide)).trans ((K34 8 (by decide) (by decide)).trans R33_8)))))))
    ((K41 2).trans ((K40 2).trans ((K38 2).trans ((K37 2 (by decide) (by decide)).trans ((K36 2 (by decide) (by decide)).trans ((K35 2 (by decide) (by decide)).trans ((K34 2 (by decide) (by decide)).trans ((K33 2 (by decide) (by decide)).trans R32_2))))))))
  exact ⟨f,F33 _ _ (F34 _ _ (F35 _ _ (F36 _ _ (F37 _ _ (F38 _ _ (F40 _ _ (F41 _ _ (walk)))))))),post⟩

private theorem swapDown (ha : admitted e m a) (he : Entry m a) {xs : Values} {k n r c : Nat}
    (h0 : r < a.xs.length) (h1 : c < a.xs.length)
    {tail : List Row} (rest : (W e m a) (exchange xs r c) (.p5 k n c) tail) :
    (W e m a) xs (.p9 k n r c) (promote r c .arm ++ tail) := by
  intro s41 H41 R41_0 R41_1 R41_9 R41_3 R41_5 R41_7 R41_8 R41_2
  have loc42 := loc (a := a) R41_0 R41_3
  obtain ⟨s42,F42,H42,K42⟩ := storeCell ha he H41 (storeIdx 7 3) (by decide) rfl
    r h0 (word xs c) (Event.mk.injEq .. |>.mpr ⟨H41.pc,H41.sp,congrArg (fun p => [DataAccess.mk true p 8]) loc42,rfl⟩) rfl rfl (by
      intro perm;rw [← loc42] at perm ⊢
      rw [storeIdxStep _ _ _ _ perm,R41_7] <;> rfl)
  have loc43 := loc (a := a) ((K42 0).trans R41_0) ((K42 5).trans R41_5)
  have A42_8 := ((K42 8).trans R41_8)
  obtain ⟨s43,F43,H43,K43⟩ := storeCell ha he H42 (storeIdx 8 5) (by decide) rfl
    c h1 (word xs r) (Event.mk.injEq .. |>.mpr ⟨H42.pc,H42.sp,congrArg (fun p => [DataAccess.mk true p 8]) loc43,rfl⟩) rfl rfl (by
      intro perm;rw [← loc43] at perm ⊢
      rw [storeIdxStep _ _ _ _ perm,A42_8] <;> rfl)
  have A43_5 := ((K43 5).trans ((K42 5).trans R41_5))
  obtain ⟨s44,F44,H44,R44_3,P44,K44⟩ := regStep ha H43 (copyReg 3 5) (by decide) rfl 3 (by decide) (addr (c))
    (by
      rw [copyStep,A43_5])
    rfl rfl (quiet e 43) (Event.mk.injEq .. |>.mpr ⟨H43.pc,H43.sp,rfl,rfl⟩)
  obtain ⟨s45,F45,H45,P45,K45⟩ := takeBranch ha H44 (.b (-120)) (by decide) rfl 14
    (by
      change s44.setPC (s44.pc + (-120)) = _
      rw [H44.pc,pcAt,BitVec.add_assoc] <;> rfl)
    rfl rfl (Event.mk.injEq .. |>.mpr ⟨H44.pc,H44.sp,rfl,rfl⟩)
  obtain ⟨f,walk,post⟩ := rest s45 H45
    ((K45 0).trans ((K44 0 (by decide) (by decide)).trans ((K43 0).trans ((K42 0).trans R41_0))))
    ((K45 1).trans ((K44 1 (by decide) (by decide)).trans ((K43 1).trans ((K42 1).trans R41_1))))
    ((K45 9).trans ((K44 9 (by decide) (by decide)).trans ((K43 9).trans ((K42 9).trans R41_9))))
    ((K45 3).trans R44_3)
    ((K45 2).trans ((K44 2 (by decide) (by decide)).trans ((K43 2).trans ((K42 2).trans R41_2))))
  exact ⟨f,F42 _ _ (F43 _ _ (F44 _ _ (F45 _ _ (walk)))),post⟩

private theorem restart (ha : admitted e m a) (_he : Entry m a) {xs : Values} {k n : Nat}
    {tail : List Row} (rest : (W e m a) xs (.p1 k n) tail) :
    (W e m a) xs (.p10 k n) (again .arm ++ tail) := by
  intro s45 H45 R45_0 R45_1 R45_9 R45_2
  obtain ⟨s46,F46,H46,P46,K46⟩ := takeBranch ha H45 (.b (-172)) (by decide) rfl 2
    (by
      change s45.setPC (s45.pc + (-172)) = _
      rw [H45.pc,pcAt,BitVec.add_assoc] <;> rfl)
    rfl rfl (Event.mk.injEq .. |>.mpr ⟨H45.pc,H45.sp,rfl,rfl⟩)
  obtain ⟨f,walk,post⟩ := rest s46 H46
    ((K46 0).trans R45_0)
    ((K46 1).trans R45_1)
    ((K46 9).trans R45_9)
    ((K46 2).trans R45_2)
  exact ⟨f,F46 _ _ (walk),post⟩

private theorem exitSort (ha : admitted e m a) (_he : Entry m a) :
    (W e m a) (sort a.epochs a.xs) (.p11) (finishSort .arm) := by
  exact fun _ h => finish ha h


noncomputable def footprint (e : Env) (a : Args) := (schedule a .arm).map (observe e a)

theorem execution (e : Env) (m : Lantern.Reference.Memory) (a : Args)
    (he : Entry m a) (ha : admitted e m a) :
    Runs e m a e.state (footprint e a) := by
  have H0 : Ready e m a a.xs 0 e.state :=
    ⟨by simpa [pcAt,ha.1.offset] using ha.2.pc,ha.2.running,rfl,rfl,fun _ _ _ => rfl,
     ha.2.loaded,ha.2.readPerm,fun p hp => (ha.2.writePerm p hp).2,
     Kept.start he ha.2.memory⟩
  have st : Steps a .arm (W e m a) :=
    ⟨beginRun ha he,
     buildMore ha he,
     buildDone ha he,
     decStart ha he,
     small ha he,
     unsorted ha he,
     removeMax ha he,
     leaf ha he,
     hasLeft ha he,
     onlyLeft ha he,
     both ha he,
     largerTie ha he,
     largerDiff ha he,
     smallerTie ha he,
     smallerDiff ha he,
     inOrderTie ha he,
     inOrderDiff ha he,
     needsSwapTie ha he,
     needsSwapDiff ha he,
     swapDown ha he,
     restart ha he,
     exitSort ha he⟩
  exact scheduleRun st e.state H0 rfl (ha.2.argRegs 0 (by simp [argsList]))
    (ha.2.argRegs 1 (by simp [argsList])) (ha.2.argRegs 2 (by simp [argsList]))

private structure Safe (e : Env) (a : Args) (l : List Event) (fuel : Nat) : Prop where
  sp : ∀ ev ∈ l, ev.low = e.state.sp
  silent : calls e l = []
  accesses : ∀ x ∈ l.flatMap Event.accesses,
    x = ⟨false, addr a.count, 8⟩ ∨
    (∃ v ∈ a.xs, x = ⟨false,addr (slot a v.toNat),8⟩) ∨
    ∃ j, j < a.xs.length ∧ ∃ w, x = ⟨w,addr (cell a j),8⟩
  steps : l.length ≤ fuel

private theorem safety (e : Env) (m : Lantern.Reference.Memory) (a : Args) (_he : Entry m a) :
    Safe e a (footprint e a) (stepBound m a) := by
  have ok := scheduleOk a .arm
  refine ⟨?_,?_,?_,by rw [footprint,List.length_map];exact ok.1⟩
  · intro ev hv
    obtain ⟨⟨i,t⟩,_,rfl⟩ := List.mem_map.mp hv
    cases t <;> rfl
  · have noneAt (r : Row) : (observe e a r).target = none := by
      obtain ⟨i,t⟩ := r
      cases t <;> rfl
    simp [calls,footprint,List.filterMap_map,Function.comp_def,noneAt]
  · intro x hx
    obtain ⟨ev,hev,hx⟩ := List.mem_flatMap.mp hx
    obtain ⟨⟨i,t⟩,hr,rfl⟩ := List.mem_map.mp hev
    have h := ok.2 _ hr
    cases t <;> simp only [observe,quiet,rd,wr,List.mem_singleton,List.not_mem_nil] at hx
    · exact .inr (.inl ⟨_,h,hx⟩)
    · exact .inl hx
    · exact .inr (.inr ⟨_,h,false,hx⟩)
    · exact .inr (.inr ⟨_,h,true,hx⟩)

private theorem access {e : Env} {m : Lantern.Reference.Memory} {a : Args} (he : Entry m a)
    {l : List Event} (hs : Safe e a l (stepBound m a))
    (w : Bool) (q : Lantern.Reference.Address) (h : q ∈ dataBytes e w l) :
    if w then contract.writable m a q else contract.readable m a q := by
  obtain ⟨x,hx,hq⟩ := List.mem_flatMap.mp (List.mem_filter.mp h).1
  obtain ⟨hx,hw⟩ := List.mem_filter.mp hx
  rw [← beq_iff_eq.mp hw]
  obtain ⟨j,hj,rfl⟩ := List.mem_map.mp hq
  rcases hs.accesses _ hx with rfl | ⟨v,hv,rfl⟩ | ⟨idx,hi,write,rfl⟩
  · exact Or.inr (.inl (addr_within_sub he.countFit (by decide : 0+8 ≤ 8) (List.mem_range.mp hj)))
  · exact Or.inr (.inr (byteV he hv (List.mem_range.mp hj)))
  · have allowed := inside hi (addr_within_sub (cellFit he hi)
      (by decide : 0+8 ≤ 8) (List.mem_range.mp hj))
    cases write
    · exact Or.inl allowed
    · exact allowed

theorem equal : spec.Equal .arm64 stepBound machine := by
  intro e m a he ha
  have hs := safety e m a he
  have runOK := execution e m a he ha
  generalize footprint e a = l at hs runOK
  obtain ⟨t,walk,retOk,result,frame⟩ := runOK
  refine ⟨⟨t, project e t l, l, walk, rfl⟩, ?_⟩
  intro f run ex
  obtain ⟨trace, hw, rfl⟩ := ex
  obtain ⟨rfl,rfl⟩ := DWalk.unique hw walk
  refine ⟨⟨result, fun q hq => Or.inl (access (e := e) he hs true q hq),
    fun q hq => Or.inl (access (e := e) he hs false q hq), fun q hq _ _ => frame q hq,
    fun failed _ _ => (failed result.1).elim, fun _ => rfl, ?_, ?_, hs.steps, rfl⟩, retOk⟩
  · intro c hc
    change c ∈ calls e trace at hc
    rw [hs.silent] at hc
    exact (List.not_mem_nil hc).elim
  · exact Nat.le_of_eq (stackUse_eq_zero_of_sp e _ hs.sp)



private theorem sameLog {e₁ e₂ : Env} (a : Args) (hp : SamePublic e₁ e₂) :
    footprint e₁ a = footprint e₂ a := by
  unfold footprint
  apply List.map_congr_left
  intro r _
  obtain ⟨i,t⟩ := r
  cases t <;> simp only [observe,quiet,rd,wr,pcAt,hp.1,hp.2.2.2.2.2.1]

theorem publicTrace : contract.PublicTrace (machine) := by
  intro e₁ e₂ m₁ m₂ a f₁ f₂ run₁ run₂ he₁ he₂ ha₁ ha₂ hp hm ex₁ ex₂
  obtain ⟨_, hw₁, _⟩ := execution e₁ m₁ a he₁ ha₁
  obtain ⟨_, hw₂, _⟩ := execution e₂ m₂ a he₂ ha₂
  obtain ⟨t₁, hx₁, rfl⟩ := ex₁
  obtain ⟨t₂, hx₂, rfl⟩ := ex₂
  rw [(DWalk.unique hx₁ hw₁).2, (DWalk.unique hx₂ hw₂).2]

  have same := sameLog a hp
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

abbrev ControlTrace := Lantern.Reference.SortByEligibility.ControlTrace machine controlExecution

theorem controlTrace : ControlTrace := by
  intro e₁ e₂ m₁ m₂ a f₁ f₂ pcs₁ pcs₂ he₁ he₂ ha₁ ha₂ hp hm ex₁ ex₂
  obtain ⟨_, hw₁, _⟩ := execution e₁ m₁ a he₁ ha₁
  obtain ⟨_, hw₂, _⟩ := execution e₂ m₂ a he₂ ha₂
  obtain ⟨t₁, hx₁, rfl⟩ := ex₁
  obtain ⟨t₂, hx₂, rfl⟩ := ex₂
  rw [(DWalk.unique hx₁ hw₁).2, (DWalk.unique hx₂ hw₂).2]
  exact congrArg (List.map Event.pc) (sameLog a hp)

private def sampleArgs : Args := ⟨0x2000038,0x2010000,[],0x2100000,0,fun _ => 0⟩
private def sampleBase : Lantern.Reference.Address := 0x37b040
private def sampleProg : Program := .ofWords sampleBase (words).toList
private def sampleData (_ : Lantern.Reference.Address) : BitVec 8 := 0
private def sampleMem : Arm64.Memory := {
  cells := fun p => if sampleBase.toNat ≤ p.toNat ∧ p.toNat < sampleBase.toNat + 192 then
    some (some Perm.rx, (sampleProg).code[(p - sampleBase).toNat]!)
    else some (some Perm.rw, sampleData p)
}
private def sampleEnv : Env := {
  state := {
    pc := sampleBase
    sp := 0x3000000
    regs := ((RegFile.empty.write 0 (addr sampleArgs.entries)).write 1 (addr sampleArgs.count)).write 2 (addr sampleArgs.table)
    mem := (sampleMem)
    status := .Running
  }
  prog := (sampleProg)
  base := sampleBase
  textBytes := 192
  calleeName := fun _ => ""
  mkEvent := event
  stackBytes := 0
  entryOffset := 0
}

private theorem sampleLoaded : (sampleProg).CodeLoaded (sampleMem) := by
  unfold Program.CodeLoaded
  refine ⟨by decide, by decide, ?_⟩
  intro i hi
  change i < 192 at hi
  have hp : (sampleBase + addr i).toNat = 0x37b040 + i := by
    rw [BitVec.toNat_add, BitVec.toNat_ofNat, show sampleBase.toNat = 0x37b040 from rfl,
      Nat.mod_eq_of_lt (by omega : i < 2 ^ 64), Nat.mod_eq_of_lt (by omega)]
  have hi' : (sampleBase + addr i - sampleBase).toNat = i := by
    rw [show sampleBase + addr i - sampleBase = addr i by bv_omega]
    rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]
  have hc : (sampleMem).cells (sampleBase + addr i) = some (some Perm.rx, (sampleProg).code[i]) := by
    simp only [sampleMem, hp, show sampleBase.toNat = 0x37b040 from rfl, hi']
    rw [ite_eq_left (by omega : 0x37b040 ≤ 0x37b040 + i ∧ 0x37b040 + i < 0x37b040 + 192),
      getElem!_pos (sampleProg).code i hi]
  change (sampleMem).read8 (sampleBase + addr i) = _ ∧ (sampleMem).perm (sampleBase + addr i) = some Perm.rx ∧
    (sampleMem).isLazyFree (sampleBase + addr i) = false
  simp [Arm64.Memory.read8, Arm64.Memory.perm, Arm64.Memory.isLazyFree, hc] <;> exact ⟨rfl, rfl⟩

private theorem samplePerm (q : Lantern.Reference.Address) (hq : 0x37b040 + 192 ≤ q.toNat) :
    (sampleMem).canRead q 1 = true ∧ (sampleMem).canWrite q 1 = true := by
  have hc : (sampleMem).cells q = some (some Perm.rw, sampleData q) := by
    change (if 0x37b040 ≤ q.toNat ∧ q.toNat < 0x37b040 + 192 then _ else _) = _
    rw [ite_eq_right (by omega : ¬(0x37b040 ≤ q.toNat ∧ q.toNat < 0x37b040 + 192))]
  simp only [Arm64.Memory.canRead, Arm64.Memory.canWrite, Arm64.Memory.allPerm, Arm64.Memory.allNoLazyFree,
    Arm64.Memory.perm, Arm64.Memory.isLazyFree, hc]
  exact ⟨rfl, rfl⟩

theorem nonVacuity : ∃ e m a, contract.entry m a ∧ (machine).admissible e m a := by
  refine ⟨(sampleEnv), (sampleMem).read8, sampleArgs, ?_, ?_⟩
  · change Entry (sampleMem).read8 sampleArgs
    constructor
    case indices => intro i hi;change i ∈ ([] : Values) at hi; contradiction
    case fields => intro i hi;change i < 0 at hi; omega
    case data => intro i hi;change i < 0 at hi;omega
    all_goals first | (unfold Fits; decide) | (unfold Apart; decide) | decide | (decide +kernel)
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
      change 0x2000038 ≤ q.toNat ∧ q.toNat < 0x2000038 + 0 at hq
      change 0x37b040 ≤ q.toNat ∧ q.toNat < 0x37b040 + 192 at h
      omega
    · intro q hq
      change 0x3000000 - 0 ≤ q.toNat ∧ q.toNat < 0x3000000 at hq
      omega
    · intro q hq
      change (0x2000038 ≤ q.toNat ∧ q.toNat < 0x2000038 + 0) ∨
        (0x2010000 ≤ q.toNat ∧ q.toNat < 0x2010000 + 8) ∨
        (0x2100000 ≤ q.toNat ∧ q.toNat < 0x2100000 + 0) at hq
      exact ((samplePerm) q (by omega)).1
    · intro q hq
      change 0x2000038 ≤ q.toNat ∧ q.toNat < 0x2000038 + 0 at hq
      omega





end Lantern.ARM64.SortByEligibility
