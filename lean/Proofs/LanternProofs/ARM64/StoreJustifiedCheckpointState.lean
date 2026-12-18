import LanternProofs.ARM64.lantern_seen_size.TailOps
import LanternProofs.StoreJustifiedCheckpointState
import LanternModels.ARM64.lantern_store_justified_checkpoint_stateImage
import LanternProofs.ARM64.lantern_app_store_slot.Loop

namespace Lantern.ARM64.StoreJustifiedCheckpointState

open Arm64 Lantern.Contract Lantern.Models Lantern.Models.ARM64
open Lantern.Reference Lantern.Reference.StoreJustifiedCheckpointState
open Lantern.Proofs.ARM64.Contract Lantern.Proofs.ARM64.Helpers Lantern.Proofs.ARM64.Helpers.Mem
open Lantern.Proofs.ARM64.lantern_app_store_slot
  (r get put load movZ regOp retInst event loadStep movZStep immOp subResult cmpStep subC subZ addRegStep subRegStep retStep
    getPutSame getPutOther getNext getPc pcAt advancePcAt pcForward)

set_option linter.unusedSimpArgs false
set_option maxHeartbeats 1500000
set_option maxRecDepth 16000

private abbrev contract := spec


abbrev stepBound (_ : Lantern.Reference.Memory) (a : Args) : Nat := budget a

private abbrev loadOff (dst base : Nat) (off : BitVec 64) : Instr :=
  .ldr .W64 .X64 false (r dst) (.Offset (r base) off)

open Lantern.Proofs.ARM64.lantern_seen_size (lsr lsl lsrStep lslStep)

private abbrev copyReg (dst src : Nat) : Instr := .logicalShift .W64 .ORR (r dst) .xzr (r src) .LSL 0


private abbrev getIndexed (d : Nat) : Instr :=
  .ldr .W64 .X64 false (r d) (.RegOffset (r 1) (r 16) .UXTX 0)
private abbrev movK (d : Nat) (v : BitVec 16) : Instr := .moveWide .W64 .MOVK (r d) v 16
private abbrev save (d b : Nat) (off : BitVec 64) : Instr := .str .X64 (r d) (.Offset (r b) off)
private abbrev cmp (x y : Nat) := regOp .SUBS .xzr (r x) (r y)
private abbrev readByte (x : Nat) : Instr := .ldr .W32 .B8 false (r 15) (.Offset (r x) 88)

abbrev words : Preset → Array (BitVec 32)
  | .mainnet => lantern_store_justified_checkpoint_state.words0
  | .minimal => lantern_store_justified_checkpoint_state.words1

def physical (p : Preset) (i : Nat) :=
  if i < 9 then (if i ≤ 2 ∨ p = .mainnet then i else if i ≤ 5 then i-2 else i-4)
  else (if p = .mainnet then 9 else 5) + (i-9)

def instrs : Preset → Array Instr
  | .mainnet => #[
    loadOff 2 0 280, loadOff 3 0 288, regOp .ADD (r 2) (r 0) (r 2),
    movZ 16 296, movK 16 8, getIndexed 4,
    movZ 16 304, movK 16 8, getIndexed 5,
    regOp .ADD (r 4) (r 1) (r 4), cmp 5 3, .bCond .HI 264,
    loadOff 6 1 48, lsr 6 6 5, movZ 7 0,
    movZ 8 0, copyReg 9 4, cmp 8 5,
    .bCond .CS 64, loadOff 13 9 104, loadOff 14 9 112,
    readByte 9, cmp 13 6, .condCompareReg .W64 true (r 6) (r 14) 2 .LS,
    .condSelect .W64 .CSINC (r 10) .xzr .xzr .CS, .addSubImm .W32 .SUBS .xzr (r 15) 0 false, .condSelect .W64 .CSEL (r 10) (r 10) .xzr .EQ,
    .cbz .W64 false (r 10) 16, loadOff 11 9 80, regOp .ADDS (r 7) (r 7) (r 11),
    .bCond .CS 180, immOp .ADD 9 9 128, immOp .ADD 8 8 1,
    .b (-64), movZ 9 51712, movK 9 15258,
    cmp 7 9, .condSelect .W64 .CSEL (r 7) (r 7) (r 9) .CS, save 7 0 256,
    movZ 8 0, cmp 8 3, .bCond .CS 96,
    loadOff 12 2 24, movZ 11 26, .logicalShift .W64 .AND (r 12) (r 12) (r 11) .LSL 0,
    movZ 11 0, cmp 8 5, .bCond .CS 52,
    loadOff 13 4 104, loadOff 14 4 112, readByte 4,
    cmp 13 6, .condCompareReg .W64 true (r 6) (r 14) 2 .LS, .condSelect .W64 .CSINC (r 10) .xzr .xzr .CS,
    .addSubImm .W32 .SUBS .xzr (r 15) 0 false, .condSelect .W64 .CSEL (r 10) (r 10) .xzr .EQ, .logicalImm .W64 .ORR (r 12) (r 12) 4,
    .logicalShift .W64 .ORR (r 12) (r 12) (r 10) .LSL 0, loadOff 11 4 80, immOp .ADD 4 4 128,
    save 11 2 16, save 12 2 24, immOp .ADD 2 2 32,
    immOp .ADD 8 8 1, .b (-96), immOp .ADD 9 0 216,
    immOp .ADD 10 0 24, .ldp .W64 false (r 16) (r 17) (.Offset (r 10) 0), .stp .W64 (r 16) (r 17) (.Offset (r 9) 0),
    .ldp .W64 false (r 16) (r 17) (.Offset (r 10) 16), .stp .W64 (r 16) (r 17) (.Offset (r 9) 16), loadOff 16 10 32,
    save 16 9 32, movZ 0 0, retInst,
    movZ 0 4, retInst, movZ 0 1,
    retInst]
  | .minimal => #[
    loadOff 2 0 280, loadOff 3 0 288, regOp .ADD (r 2) (r 0) (r 2),
    loadOff 4 1 4392, loadOff 5 1 4400, regOp .ADD (r 4) (r 1) (r 4),
    cmp 5 3, .bCond .HI 264, loadOff 6 1 48,
    lsr 6 6 3, movZ 7 0, movZ 8 0,
    copyReg 9 4, cmp 8 5, .bCond .CS 64,
    loadOff 13 9 104, loadOff 14 9 112, readByte 9,
    cmp 13 6, .condCompareReg .W64 true (r 6) (r 14) 2 .LS, .condSelect .W64 .CSINC (r 10) .xzr .xzr .CS,
    .addSubImm .W32 .SUBS .xzr (r 15) 0 false, .condSelect .W64 .CSEL (r 10) (r 10) .xzr .EQ, .cbz .W64 false (r 10) 16,
    loadOff 11 9 80, regOp .ADDS (r 7) (r 7) (r 11), .bCond .CS 180,
    immOp .ADD 9 9 128, immOp .ADD 8 8 1, .b (-64),
    movZ 9 51712, movK 9 15258, cmp 7 9,
    .condSelect .W64 .CSEL (r 7) (r 7) (r 9) .CS, save 7 0 256, movZ 8 0,
    cmp 8 3, .bCond .CS 96, loadOff 12 2 24,
    movZ 11 26, .logicalShift .W64 .AND (r 12) (r 12) (r 11) .LSL 0, movZ 11 0,
    cmp 8 5, .bCond .CS 52, loadOff 13 4 104,
    loadOff 14 4 112, readByte 4, cmp 13 6,
    .condCompareReg .W64 true (r 6) (r 14) 2 .LS, .condSelect .W64 .CSINC (r 10) .xzr .xzr .CS, .addSubImm .W32 .SUBS .xzr (r 15) 0 false,
    .condSelect .W64 .CSEL (r 10) (r 10) .xzr .EQ, .logicalImm .W64 .ORR (r 12) (r 12) 4, .logicalShift .W64 .ORR (r 12) (r 12) (r 10) .LSL 0,
    loadOff 11 4 80, immOp .ADD 4 4 128, save 11 2 16,
    save 12 2 24, immOp .ADD 2 2 32, immOp .ADD 8 8 1,
    .b (-96), immOp .ADD 9 0 216, immOp .ADD 10 0 24,
    .ldp .W64 false (r 16) (r 17) (.Offset (r 10) 0), .stp .W64 (r 16) (r 17) (.Offset (r 9) 0), .ldp .W64 false (r 16) (r 17) (.Offset (r 10) 16),
    .stp .W64 (r 16) (r 17) (.Offset (r 9) 16), loadOff 16 10 32, save 16 9 32,
    movZ 0 0, retInst, movZ 0 4,
    retInst, movZ 0 1, retInst]

theorem decoded (p : Preset) (i : Fin (words p).size) :
    decode (words p)[i.val]! = some (instrs p)[i.val]! := by
  cases p <;> decide +revert

def program (e : Env) (p : Preset) : Program := .ofWords e.base (words p).toList

structure Image (e : Env) (p : Preset) : Prop where
  offset : e.entryOffset = 0
  size : e.textBytes = (words p).size * 4
  prog : e.prog = program e p
  mkEvent : e.mkEvent = event

def admitted (e : Env) (m : Lantern.Reference.Memory) (a : Args) : Prop :=
  Image e a.preset ∧ Admissible (argsList a) 0 (contract.readable m a) (contract.writable m a) e m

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
    (placed : e.prog.CodeLoaded s.mem) {i : Fin (words p).size} (pc : s.pc = pcAt e i.val) :
    e.prog.fetchMem s.mem s.pc = some (instrs p)[i.val]! := by
  rw [h.prog] at placed ⊢
  rw [pc, pcAt, program, fetch_word_at _ _ _ placed ⟨i.val, i.isLt⟩]
  have ix : i.val < (words p).size := i.isLt
  simpa only [getElem!_pos (words p) i.val ix] using decoded p i

private theorem loadField (p : Program) (s : State) (dst base : Nat) (off : BitVec 64)
    (hc : s.mem.canRead (get s base + off) 8 = true) :
    p.evalInst (loadOff dst base off) s =
      (put s dst (s.mem.read64 (get s base + off))).advancePC := by
  change s.mem.canRead (s.readReg64 (.gpr (BitVec.ofNat 5 base)) + off) 8 = true at hc
  simp [Program.evalInst, execInstWithSvc, execLdr, checkAddrSPAligned, checkRegSPAligned,
    evalAddrMode, AddrMode.baseReg, MemWidth.bytes, Memory.readSized, argReg, hc]
  rfl

private theorem codeAfterStore {p : Preset} {e : Env} (h : Image e p) {mem : Arm64.Memory} {out : Nat}
    (hf : Fits out 8) (v : BitVec 64) (apart : ∀ p, Within out 8 p → ¬image e p)
    (hc : e.prog.CodeLoaded mem) : e.prog.CodeLoaded (mem.write64 (addr out) v) := by
  rw [Program.CodeLoaded] at hc ⊢
  obtain ⟨hal, hfit, hcells⟩ := hc
  refine ⟨hal, hfit, fun i hi => ?_⟩
  obtain ⟨hread, hp, hl⟩ := hcells i hi
  have hsize : e.prog.code.length = (words p).size * 4 := by
    rw [h.prog, program, ofWords_code_length]
    cases p <;> decide
  have hbase : e.prog.base = e.base := by rw [h.prog, program]; rfl
  have hout : ¬Within out 8 (e.prog.base + addr i) := fun hw => by
    apply apart _ hw
    rw [hbase, hsize] at hfit
    have hi' : i < (words p).size * 4 := hsize ▸ hi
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

private theorem one {e : Env} {s t : State} {ev : Event} {p : Preset} {i : Fin (words p).size}
    (hi : Image e p) (hc : e.prog.CodeLoaded s.mem) (hr : s.status = .Running)
    (hp : s.pc = pcAt e i.val) (noRet : isReturn (instrs p)[i.val]! = false)
    (noCall : isCall (instrs p)[i.val]! = false)
    (step : e.prog.evalInst (instrs p)[i.val]! s = t)
    (observed : event (instrs p)[i.val]! s = ev) : Fragment e s t ev := by
  intro f events walk
  have hw := dwalk_flat_step (prog := e.prog) (mkEv := e.mkEvent) (t := f) (evs := events)
    hr (fetch hi hc hp) noRet noCall
  rw [step, show e.mkEvent (instrs p)[i.val]! s = ev by rw [hi.mkEvent, observed]] at hw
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


private structure Ready (e : Env) (m : Lantern.Reference.Memory) (a : Args)
     (i : Nat) (s : State) : Prop where
  pc : s.pc = pcAt e i
  running : s.status = .Running
  sp : s.sp = e.state.sp
  fp : floatingState s = floatingState e.state
  saved : ∀ j, 18 ≤ j → j ≤ 30 → get s j = get e.state j
  loaded : e.prog.CodeLoaded s.mem
  read : ∀ p, Readable a p → s.mem.canRead p 1 = true
  write : ∀ p, Writable a p → s.mem.canWrite p 1 = true
  kept : ∀ q, s.mem.read8 q = m q

private def Runs (e : Env) (m : Lantern.Reference.Memory) (a : Args) (s : State) (log : List Event) :=
  ∃ f, DWalk e.prog e.mkEvent 0 s f log ∧ (machine).returned e f ∧
    (spec).result m a (get f 0).toNat f.mem.read8 ∧
    (∀ p, ¬Writable a p → f.mem.read8 p = m p) ∧
    ((get f 0).toNat ≠ 0 → ∀ p, Within a.store a.storeBytes p → f.mem.read8 p = m p)

variable {e : Env} {m : Lantern.Reference.Memory} {a : Args} {s : State} {n i : Nat}


private theorem Ready.flags (h : Ready e m a i s) (p : PState) :
    Ready e m a (i+1) (s.setPState p).advancePC :=
  ⟨advancePcAt (s := s.setPState p) h.pc,h.running,h.sp,h.fp,h.saved,h.loaded,h.read,h.write,h.kept⟩

private theorem Ready.advance (h : Ready e m a i s) (j : Nat) (lo : j < 18)
    (v : BitVec 64) : Ready e m a (i+1) (put s j v).advancePC := by
  refine ⟨advancePcAt (s := put s j v) h.pc,h.running,h.sp,h.fp,?_,h.loaded,h.read,h.write,h.kept⟩
  intro r l u
  rw [getNext,getPutOther _ _ _ _ (apartReg l u lo),h.saved r l u]

private theorem putReg {s : State} {i : Nat} {ev : Event} {d : Nat} {x : BitVec 64}
    (h : let b := (put s d x).advancePC
         Fragment e s b ev ∧ Ready e m a (i+1) b) (small : d < 18) :
    ∃ b, Fragment e s b ev ∧ Ready e m a (i+1) b ∧ get b d = x ∧ b.pstate = s.pstate ∧
      ∀ k, k < 31 → k ≠ d → get b k = get s k := by
  refine ⟨_,h.1,h.2,?_,rfl,?_⟩
  · rw [getNext,getPutSame _ _ _ (by intro eq; have := congrArg BitVec.toNat eq; simp only [BitVec.toNat_ofNat] at this;omega)]
  · intro k hk ne
    rw [getNext,getPutOther]
    intro eq
    have := congrArg BitVec.toNat eq
    simp only [BitVec.toNat_ofNat] at this
    omega

private theorem cmpReg {orig : Lantern.Reference.Memory} (ha : admitted e orig a) {s : State} {i : Nat} (h : Ready e m a i s)
    (op : Instr) (hi : i < (words a.preset).size) (hw : (instrs a.preset)[i]! = op) (flags : PState)
    (step : e.prog.evalInst op s = (s.setPState flags).advancePC)
    (hx : isReturn op = false) (hy : isCall op = false)
    (eq : event op s = quiet e i) :
    ∃ b, Fragment e s b (quiet e i) ∧ Ready e m a (i+1) b ∧ b.pstate = flags ∧
      ∀ k, get b k = get s k := by
  refine ⟨_,?_,h.flags flags,rfl,fun _ => rfl⟩
  apply one (i := ⟨i,hi⟩) ha.1 h.loaded h.running h.pc
  all_goals rw [hw] <;> assumption

private theorem takeBranch {orig : Lantern.Reference.Memory} (ha : admitted e orig a) {s : State} {i : Nat} (h : Ready e m a i s)
    (op : Instr) (hi : i < (words a.preset).size) (hw : (instrs a.preset)[i]! = op) (target : Nat)
    (step : e.prog.evalInst op s = s.setPC (pcAt e target))
    (hx : isReturn op = false) (hy : isCall op = false)
    (eq : event op s = quiet e i) :
    ∃ b, Fragment e s b (quiet e i) ∧ Ready e m a target b ∧ b.pstate = s.pstate ∧
      ∀ k, get b k = get s k := by
  refine ⟨s.setPC (pcAt e target),?_,⟨rfl,h.running,h.sp,h.fp,h.saved,h.loaded,h.read,h.write,h.kept⟩,rfl,fun _ => rfl⟩
  apply one (i := ⟨i,hi⟩) ha.1 h.loaded h.running h.pc
  all_goals rw [hw] <;> assumption

private theorem addrVal {x : Nat} (h : x < 2^64) : (addr x).toNat = x := Nat.mod_eq_of_lt h

private theorem addrSum (x y : Nat) : addr x + addr y = addr (x+y) := by
  simp only [addr,BitVec.ofNat_add]



private theorem regStep {orig : Lantern.Reference.Memory} (ha : admitted e orig a) (h : Ready e m a i s)
    (op : Instr) (hi : i < (words a.preset).size) (hw : (instrs a.preset)[i]! = op) (d : Nat) (lo : d < 18) (v : BitVec 64)
    (step : e.prog.evalInst op s = (put s d v).advancePC)
    (hx : isReturn op = false) (hy : isCall op = false)
    (ev : Event) (eq : event op s = ev) :
    ∃ b, Fragment e s b ev ∧ Ready e m a (i+1) b ∧ get b d = v ∧ b.pstate = s.pstate ∧
      ∀ k, k < 31 → k ≠ d → get b k = get s k := by
  refine putReg (i := i) ⟨?_,h.advance d lo v⟩ lo
  apply one (i := ⟨i,hi⟩) ha.1 h.loaded h.running h.pc
  all_goals rw [hw] <;> assumption


def rd (e : Env) (i p : Nat) : Event :=
  ⟨pcAt e i,e.state.sp,[⟨false,addr p,8⟩],none⟩
def wr (e : Env) (i p : Nat) : Event :=
  ⟨pcAt e i,e.state.sp,[⟨true,addr p,8⟩],none⟩


private theorem Ready.load (h : Ready e m a i s) {p v : Nat} (g : Grant a false p 8)
    (eq : u64At m p = v) : s.mem.canRead (addr p) 8 = true ∧ s.mem.read64 (addr p) = addr v := by
  refine ⟨canRead8_of_canRead1 _ _ (fun _ hj => h.read _ (g.byte hj)),?_⟩
  rw [← eq,← read64_toNat_eq_u64At s.mem m h.kept p]
  simp [addr]

private theorem Ready.byte (h : Ready e m a i s) {p v : Nat} (g : Grant a false p 1)
    (eq : (byteAt m p).toNat = v) :
    s.mem.canRead (addr p) 1 = true ∧ (s.mem.read8 (addr p)).zeroExtend 64 = addr v := by
  have := g.fit
  unfold Fits at this
  refine ⟨h.read _ (g.ok _ ?_),?_⟩
  · unfold Within
    rw [BitVec.toNat_ofNat,Nat.mod_eq_of_lt (by omega)]
    omega
  · rw [h.kept,← eq]
    change (m (addr p)).zeroExtend 64 = addr (m (addr p)).toNat
    apply BitVec.eq_of_toNat_eq
    rw [BitVec.toNat_setWidth,BitVec.toNat_ofNat]

private theorem readSmall (p : Program) (s : State) (x : Nat)
    (hc : s.mem.canRead (get s x + 88) 1 = true) :
    p.evalInst (readByte x) s =
      (put s 15 ((s.mem.read8 (get s x + 88)).zeroExtend 64)).advancePC := by
  change s.mem.canRead (s.readReg64 (.gpr (BitVec.ofNat 5 x)) + 88#64) 1 = true at hc
  simp [Program.evalInst,execInstWithSvc,execLdr,checkAddrSPAligned,checkRegSPAligned,
    evalAddrMode,AddrMode.baseReg,MemWidth.bytes,Memory.readSized,argReg,hc,State.writeReg]
  <;> rfl

private theorem indexed (p : Program) (s : State) (dst : Nat)
    (hc : s.mem.canRead (get s 1 + get s 16) 8 = true) :
    p.evalInst (getIndexed dst) s =
      (put s dst (s.mem.read64 (get s 1 + get s 16))).advancePC := by
  change s.mem.canRead (s.readReg64 (.gpr 1#5) + s.readReg64 (.gpr 16#5)) 8 = true at hc
  simp [Program.evalInst,execInstWithSvc,execLdr,checkAddrSPAligned,checkRegSPAligned,
    evalAddrMode,AddrMode.baseReg,MemWidth.bytes,Memory.readSized,argReg,extendVal,hc]
  <;> rfl

private theorem storeAt (p : Program) (s : State) (d x : Nat) (off : BitVec 64)
    (hc : s.mem.canWrite (get s x + off) 8 = true) :
    p.evalInst (save d x off) s =
      (s.setMem (s.mem.write64 (get s x + off) (get s d))).advancePC := by
  change s.mem.canWrite (s.readReg64 (.gpr (BitVec.ofNat 5 x)) + off) 8 = true at hc
  simp [Program.evalInst,execInstWithSvc,execStr,checkAddrSPAligned,checkRegSPAligned,
    evalAddrMode,AddrMode.baseReg,MemWidth.bytes,Memory.writeSized,argReg,hc]
  <;> rfl

private theorem Ready.store {orig : Lantern.Reference.Memory} (ha : admitted e orig a)
    (h : Ready e m a i s) {p v : Nat} (g : Grant a true p 8) (hv : v < 2^64) :
    let post := s.mem.write64 (addr p) (addr v)
    s.mem.canWrite (addr p) 8 = true ∧ Ready e post.read8 a i (s.setMem post) ∧
      Put m post.read8 p v := by
  let post := s.mem.write64 (addr p) (addr v)
  refine ⟨canWrite8_of_canWrite1 _ _ (fun _ hj => h.write _ (g.byte hj)),?_,?_⟩
  · refine ⟨h.pc,h.running,h.sp,h.fp,h.saved,?_,?_,?_,fun _ => rfl⟩
    · exact codeAfterStore ha.1 g.fit (addr v) (fun q hq => ha.2.dataApart q (g.ok q hq)) h.loaded
    · intro q hq
      have hr := h.read q hq
      change post.canRead q 1 = true
      simp only [post,Arm64.Memory.canRead,Arm64.Memory.allPerm,Arm64.Memory.allNoLazyFree,
        Bool.and_true,Bool.and_eq_true,perm_write64] at hr ⊢
      refine ⟨hr.1,?_⟩
      have hl : s.mem.isLazyFree q = false := by simpa using hr.2
      simp [isLazyFree_write64_false s.mem (addr p) q (addr v) hl]
    · intro q hq
      change post.canWrite q 1 = true
      simpa only [post,Arm64.Memory.canWrite,Arm64.Memory.allPerm,perm_write64] using h.write q hq
  · exact ⟨(readLE_write64 s.mem _ (addr v) g.fit).trans (addrVal hv),
      fun q hq => (read8_write64_outside s.mem _ g.fit (addr v) q hq).trans (h.kept q)⟩

private theorem Ready.inc (h : Ready e m a i s) : Ready e m a (i+1) s.advancePC :=
  ⟨advancePcAt h.pc,h.running,h.sp,h.fp,h.saved,h.loaded,h.read,h.write,h.kept⟩

private theorem Ready.assign (h : Ready e m a i s) (j : Nat) (lo : j < 18)
    (v : BitVec 64) : Ready e m a i (put s j v) := by
  refine ⟨h.pc,h.running,h.sp,h.fp,?_,h.loaded,h.read,h.write,h.kept⟩
  intro k l u
  rw [getPutOther _ _ _ _ (apartReg l u lo),h.saved k l u]

private theorem Ready.ps (h : Ready e m a i s) (flags : PState) :
    Ready e m a i (s.setPState flags) :=
  ⟨h.pc,h.running,h.sp,h.fp,h.saved,h.loaded,h.read,h.write,h.kept⟩

private theorem getPS (s : State) (p : PState) (i : Nat) : get (s.setPState p) i = get s i := rfl




private theorem insertHigh (p : Program) (s : State) (d : Nat) (v : BitVec 16) :
    p.evalInst (movK d v) s =
    (put s d ((get s d &&& 0xffffffff0000ffff#64) ||| (v.zeroExtend 64 <<< (16 : Nat)))).advancePC := by
  simp [Program.evalInst,execInstWithSvc,State.readReg,State.writeReg]
  <;> rfl

private theorem addFlags (p : Program) (s : State) :
    p.evalInst (regOp .ADDS (r 7) (r 7) (r 11)) s =
    ((put s 7 (get s 7 + get s 11)).setPState (AddWithCarry64 (get s 7) (get s 11) false).2).advancePC := by
  simp [Program.evalInst,execInstWithSvc,execAddSubShift,evalAddSub,
    shiftVal,shift64,addWithCarry64_false_res,State.readReg,State.writeReg]
  <;> rfl

private theorem ccmp (p : Program) (s : State) :
    p.evalInst (.condCompareReg .W64 true (r 6) (r 14) 2 .LS) s =
    (s.setPState (if ConditionHolds .LS s.pstate then
      (AddWithCarry64 (get s 6) (~~~get s 14) true).2 else PState.ofBits4 2)).advancePC := by
  cases hc : ConditionHolds .LS s.pstate <;>
    simp [Program.evalInst,execInstWithSvc,execCondCompare,hc,evalAddSub,State.readReg]
  <;> rfl

private theorem chooseActive (p : Program) (s : State) :
    p.evalInst (.condSelect .W64 .CSINC (r 10) .xzr .xzr .CS) s =
    (put s 10 (if ConditionHolds .CS s.pstate then 0 else 1)).advancePC := by
  simp [Program.evalInst,execInstWithSvc,State.readReg,State.writeReg,State.readReg64]
  <;> rfl

private theorem cmpByte (p : Program) (s : State) :
    p.evalInst (.addSubImm .W32 .SUBS .xzr (r 15) 0 false) s =
      (s.setPState (AddWithCarry32 ((get s 15).truncate 32) (~~~0) true).2).advancePC := by
  simp [Program.evalInst,execInstWithSvc,evalAddSub,State.readReg,State.writeReg,State.writeReg64]
  <;> rfl

private theorem liveBit (a : Args) (i : Nat) :
    (if ConditionHolds .EQ (AddWithCarry32 ((addr (slash a i)).truncate 32) (~~~0) true).2 then
      (if ConditionHolds .CS (if ConditionHolds .LS (AddWithCarry64 (addr (act a i)) (~~~addr (now a)) true).2 then
          (AddWithCarry64 (addr (now a)) (~~~addr (stop a i)) true).2 else PState.ofBits4 2) then
          (0 : BitVec 64) else 1) else 0) = addr (mark a i) := by
  have se : ConditionHolds .EQ (AddWithCarry32 ((addr (slash a i)).truncate 32) (~~~0) true).2 =
      decide (slash a i = 0) := by unfold slash; cases (a.validator i).slashed <;> decide
  have pair : ConditionHolds .LS (AddWithCarry64 (addr (act a i)) (~~~addr (now a)) true).2 =
      decide (act a i ≤ now a) := by
    rw [condLS,addrVal (UInt64.toNat_lt _),addrVal (UInt64.toNat_lt _)]
  have check : ConditionHolds .CS (AddWithCarry64 (addr (now a)) (~~~addr (stop a i)) true).2 =
      decide (stop a i ≤ now a) := by
    rw [condCS,addrVal (UInt64.toNat_lt _),addrVal (UInt64.toNat_lt _)]
  rw [se,pair]
  by_cases click : act a i ≤ now a
  · rw [decide_eq_true click,ite_eq_left (Eq.refl true),check]
    by_cases clear : slash a i = 0
    · rw [decide_eq_true clear,ite_eq_left (Eq.refl true)]
      by_cases older : now a < stop a i
      · rw [decide_eq_false (Nat.not_le.mpr older),mark,(live_eq a i).mpr ⟨click,older,clear⟩]
        rfl
      · have h : live a i = false := Bool.eq_false_iff.mpr (by intro hx;have := (live_eq a i).mp hx;omega)
        rw [decide_eq_true (Nat.le_of_not_lt older),mark,h]
        rfl
    · have h : live a i = false := Bool.eq_false_iff.mpr (by intro hx;have := (live_eq a i).mp hx;omega)
      rw [decide_eq_false clear,mark,h]
      rfl
  · have h : live a i = false := Bool.eq_false_iff.mpr (by intro hx;have := (live_eq a i).mp hx;omega)
    rw [decide_eq_false click,mark,h]
    cases decide (slash a i = 0) <;> rfl

private theorem keepActive (p : Program) (s : State) :
    p.evalInst (.condSelect .W64 .CSEL (r 10) (r 10) .xzr .EQ) s =
    (put s 10 (if ConditionHolds .EQ s.pstate then get s 10 else 0)).advancePC := by
  simp [Program.evalInst,execInstWithSvc,State.readReg,State.writeReg,show s.readReg64 .xzr = 0#64 from rfl]
  <;> rfl

private theorem chooseMax (p : Program) (s : State) :
    p.evalInst (.condSelect .W64 .CSEL (r 7) (r 7) (r 9) .CS) s =
    (put s 7 (if ConditionHolds .CS s.pstate then get s 7 else get s 9)).advancePC := by
  simp [Program.evalInst,execInstWithSvc,State.readReg,State.writeReg]
  <;> rfl

private theorem maskStep (p : Program) (s : State) :
    p.evalInst (.logicalShift .W64 .AND (r 12) (r 12) (r 11) .LSL 0) s =
    (put s 12 (get s 12 &&& get s 11)).advancePC := by
  simp [Program.evalInst,execInstWithSvc,State.readReg,State.writeReg,shiftVal,shift64,evalLogical]
  <;> rfl

private theorem addTag (p : Program) (s : State) :
    p.evalInst (.logicalImm .W64 .ORR (r 12) (r 12) 4) s =
    (put s 12 (get s 12 ||| 4)).advancePC := by
  simp [Program.evalInst,execInstWithSvc,State.readReg,State.writeReg,evalLogical]
  <;> rfl

private theorem addBit (p : Program) (s : State) :
    p.evalInst (.logicalShift .W64 .ORR (r 12) (r 12) (r 10) .LSL 0) s =
    (put s 12 (get s 12 ||| get s 10)).advancePC := by
  simp [Program.evalInst,execInstWithSvc,State.readReg,State.writeReg,shiftVal,shift64,evalLogical]
  <;> rfl

private theorem shiftSlot (a : Args) :
    addr a.slot.toNat >>> (if a.preset = .mainnet then 5 else 3 : Nat) = addr (now a) := by
  apply BitVec.eq_of_toNat_eq
  rw [BitVec.toNat_ushiftRight,addrVal (UInt64.toNat_lt _),addrVal (UInt64.toNat_lt _),
    Nat.shiftRight_eq_div_pow]
  exact (epoch_eq a).symm

private theorem maskFlags (x : UInt64) :
    addr x.toNat &&& 26 = addr (x.toNat &&& 26) := by
  change addr x.toNat &&& addr 26 = _
  simp only [addr,BitVec.ofNat_and]

private theorem orFlags (x y : Nat) : addr x ||| addr y = addr (x ||| y) := by
  simp only [addr,BitVec.ofNat_or]


def observe (e : Env) (a : Args) (r : Row) : Event :=
  let k := physical a.preset r.1
  match r.2 with
  | .quiet => quiet e k
  | .entries => rd e k (a.store+280)
  | .count => rd e k (a.store+288)
  | .validators => rd e k (field a)
  | .length => rd e k (field a+8)
  | .slot => rd e k (a.state+48)
  | .total => wr e k (a.store+256)
  | .activation i => rd e k (record a i+104)
  | .exiting i => rd e k (record a i+112)
  | .slashed i => ⟨pcAt e k,e.state.sp,[⟨false,addr (record a i+88),1⟩],none⟩
  | .balance i => rd e k (record a i+80)
  | .flags i => rd e k (row a i+24)
  | .saveBal i => wr e k (row a i+16)
  | .saveFlags i => wr e k (row a i+24)
  | .src i => rd e k (a.store+24+8*i)
  | .dst i => wr e k (a.store+216+8*i)
  | .pairIn i => ⟨pcAt e k,e.state.sp,[⟨false,addr (a.store+24+8*i),8⟩,⟨false,addr (a.store+24+8*i)+8,8⟩],none⟩
  | .pairOut i => ⟨pcAt e k,e.state.sp,[⟨true,addr (a.store+216+8*i),8⟩,⟨true,addr (a.store+216+8*i)+8,8⟩],none⟩

private def W (e : Env) (m : Lantern.Reference.Memory) (a : Args) : Obligation :=
  fun p rows => match p with
  | .p0 => ∀ s, Ready e m a (physical a.preset 0) s →
      get s 0 = addr (a.store) → get s 1 = addr (a.state) →
      Runs e m a s (rows.map (observe e a))
  | .p1 => ∀ s, Ready e m a (physical a.preset 12) s →
      get s 0 = addr (a.store) → get s 1 = addr (a.state) →
      get s 2 = addr (row a 0) → get s 3 = addr (a.count) →
      get s 5 = addr (a.size) → get s 4 = addr (record a 0) →
      Runs e m a s (rows.map (observe e a))
  | .p2 i => ∀ s, Ready e m a (physical a.preset 17) s →
      get s 0 = addr (a.store) → get s 2 = addr (row a 0) →
      get s 3 = addr (a.count) → get s 5 = addr (a.size) →
      get s 4 = addr (record a 0) → get s 6 = addr (now a) →
      get s 8 = addr (i) → get s 7 = addr (prefixSum a i) →
      get s 9 = addr (record a i) →
      Runs e m a s (rows.map (observe e a))
  | .p3 i => ∀ s, Ready e m a (physical a.preset 19) s →
      get s 0 = addr (a.store) → get s 2 = addr (row a 0) →
      get s 3 = addr (a.count) → get s 5 = addr (a.size) →
      get s 4 = addr (record a 0) → get s 6 = addr (now a) →
      get s 8 = addr (i) → get s 7 = addr (prefixSum a i) →
      get s 9 = addr (record a i) →
      Runs e m a s (rows.map (observe e a))
  | .p4 i => ∀ s, Ready e m a (physical a.preset 27) s →
      get s 0 = addr (a.store) → get s 2 = addr (row a 0) →
      get s 3 = addr (a.count) → get s 5 = addr (a.size) →
      get s 4 = addr (record a 0) → get s 6 = addr (now a) →
      get s 8 = addr (i) → get s 7 = addr (prefixSum a i) →
      get s 9 = addr (record a i) → get s 10 = addr (mark a i) →
      Runs e m a s (rows.map (observe e a))
  | .p5 i => ∀ s, Ready e m a (physical a.preset 31) s →
      get s 0 = addr (a.store) → get s 2 = addr (row a 0) →
      get s 3 = addr (a.count) → get s 5 = addr (a.size) →
      get s 4 = addr (record a 0) → get s 6 = addr (now a) →
      get s 8 = addr (i) → get s 7 = addr (prefixSum a (i+1)) →
      get s 9 = addr (record a i) →
      Runs e m a s (rows.map (observe e a))
  | .p6 => ∀ s, Ready e m a (physical a.preset 34) s →
      get s 0 = addr (a.store) → get s 2 = addr (row a 0) →
      get s 3 = addr (a.count) → get s 5 = addr (a.size) →
      get s 4 = addr (record a 0) → get s 6 = addr (now a) →
      get s 7 = addr (prefixSum a a.size) →
      Runs e m a s (rows.map (observe e a))
  | .p7 => ∀ s, Ready e m a (physical a.preset 38) s →
      get s 0 = addr (a.store) → get s 2 = addr (row a 0) →
      get s 3 = addr (a.count) → get s 5 = addr (a.size) →
      get s 4 = addr (record a 0) → get s 6 = addr (now a) →
      get s 7 = addr (total a) →
      Runs e m a s (rows.map (observe e a))
  | .p8 i => ∀ b s, Ready e b a (physical a.preset 40) s →
      Frame m a b → Filled a i b →
      get s 0 = addr (a.store) → get s 2 = addr (row a i) →
      get s 3 = addr (a.count) → get s 5 = addr (a.size) →
      get s 4 = addr (record a (min i a.size)) → get s 6 = addr (now a) →
      get s 8 = addr (i) →
      Runs e m a s (rows.map (observe e a))
  | .p9 i => ∀ b s, Ready e b a (physical a.preset 42) s →
      Frame m a b → Filled a i b →
      get s 0 = addr (a.store) → get s 2 = addr (row a i) →
      get s 3 = addr (a.count) → get s 5 = addr (a.size) →
      get s 4 = addr (record a (min i a.size)) → get s 6 = addr (now a) →
      get s 8 = addr (i) →
      Runs e m a s (rows.map (observe e a))
  | .p10 i => ∀ b s, Ready e b a (physical a.preset 48) s →
      Frame m a b → Filled a i b →
      get s 0 = addr (a.store) → get s 2 = addr (row a i) →
      get s 3 = addr (a.count) → get s 5 = addr (a.size) →
      get s 4 = addr (record a i) → get s 6 = addr (now a) →
      get s 8 = addr (i) → get s 12 = addr (keep a i) →
      Runs e m a s (rows.map (observe e a))
  | .p11 i => ∀ b s, Ready e b a (physical a.preset 56) s →
      Frame m a b → Filled a i b →
      get s 0 = addr (a.store) → get s 2 = addr (row a i) →
      get s 3 = addr (a.count) → get s 5 = addr (a.size) →
      get s 4 = addr (record a i) → get s 6 = addr (now a) →
      get s 10 = addr (mark a i) → get s 8 = addr (i) →
      get s 12 = addr (keep a i) →
      Runs e m a s (rows.map (observe e a))
  | .p12 i => ∀ b s, Ready e b a (physical a.preset 60) s →
      Frame m a b → Filled a i b →
      get s 0 = addr (a.store) → get s 2 = addr (row a i) →
      get s 3 = addr (a.count) → get s 5 = addr (a.size) →
      get s 4 = addr (record a (min (i+1) a.size)) → get s 6 = addr (now a) →
      get s 8 = addr (i) → get s 12 = addr (newFlags a i) →
      get s 11 = addr (newBalance a i) →
      Runs e m a s (rows.map (observe e a))
  | .p13 => ∀ b s, Ready e b a (physical a.preset 65) s →
      Frame m a b → Filled a a.count b →
      get s 0 = addr (a.store) →
      Runs e m a s (rows.map (observe e a))
  | .p14 => ∀ b s, Ready e b a (physical a.preset 73) s →
      Frame m a b → Published a b →
      Runs e m a s (rows.map (observe e a))
  | .p15 => ∀ s, Ready e m a (physical a.preset 75) s →
      Runs e m a s (rows.map (observe e a))
  | .p16 => ∀ s, Ready e m a (physical a.preset 77) s →
      Runs e m a s (rows.map (observe e a))

private theorem step_ldp (prog : Arm64.Program) (rt1 rt2 rn : BitVec 5) (off ea1 ea2 : BitVec 64) (s : Arm64.State)
    (h1 : rt1 ≠ 31#5) (h2 : rt2 ≠ 31#5) (hea1 : s.readReg64 (.gpr rn) + off = ea1) (hea2 : ea1 + 8#64 = ea2)
    (hcan1 : s.mem.canRead ea1 8 = true) (hcan2 : s.mem.canRead ea2 8 = true) :
    prog.evalInst (.ldp .W64 false (.gpr rt1) (.gpr rt2) (.Offset (.gpr rn) off)) s =
      { s with
        regs := (s.regs.write rt1 (s.mem.read64 ea1)).write rt2 (s.mem.read64 ea2)
        pc := s.pc + 4#64 } := by
  have hb1 : (rt1 == 31#5) = false := beq_false_of_ne h1
  have hb2 : (rt2 == 31#5) = false := beq_false_of_ne h2
  simp only [Arm64.Program.evalInst, Arm64.execInstWithSvc, execLdp, checkAddrSPAligned,
    checkRegSPAligned, AddrMode.baseReg, evalAddrMode, hea1, hea2, MemWidth.bytes,
    hcan1, hcan2, Bool.and_true, Bool.not_true, Bool.false_eq_true, ↓reduceIte,
    Arm64.Memory.readSized, Arm64.State.writeReg, Arm64.State.writeReg64, hb1, hb2,
    Arm64.State.advancePC]

private theorem step_stp (prog : Arm64.Program) (rt1 rt2 rn : BitVec 5) (off ea1 ea2 : BitVec 64) (s : Arm64.State)
    (hea1 : s.readReg64 (.gpr rn) + off = ea1) (hea2 : ea1 + 8#64 = ea2)
    (hcan1 : s.mem.canWrite ea1 8 = true) (hcan2 : s.mem.canWrite ea2 8 = true) :
    prog.evalInst (.stp .W64 (.gpr rt1) (.gpr rt2) (.Offset (.gpr rn) off)) s =
      { s with
        mem := (s.mem.write64 ea1 (s.readReg64 (.gpr rt1))).write64 ea2 (s.readReg64 (.gpr rt2))
        pc := s.pc + 4#64 } := by
  simp only [Arm64.Program.evalInst, Arm64.execInstWithSvc, execStp, checkAddrSPAligned,
    checkRegSPAligned, AddrMode.baseReg, evalAddrMode, hea1, hea2, MemWidth.bytes,
    hcan1, hcan2, Bool.and_true, Bool.not_true, Bool.false_eq_true, ↓reduceIte,
    Arm64.Memory.writeSized, Arm64.State.advancePC, Arm64.State.setMem]


private theorem shortStoremainnet (hp : a.preset = .mainnet) (ha : admitted e m a) (he : Entry m a)
    (h0 : a.count < a.size)
    {tail : List Row} (rest : (W e m a) (.p16) tail) :
    (W e m a) (.p0) (shortStorePath .mainnet .arm ++ tail) := by
  intro s0 H0 R0_0 R0_1
  change Ready e m a 0 s0 at H0
  rw [List.map_append];simp [shortStorePath,observe,physical,hp]
  have A0 : get s0 0 + 280 = addr (a.store+280) := by rw [R0_0];change addr _ + addr 280 = _;rw [addrSum]
  obtain ⟨C0,V0⟩ := H0.load (he.grantEntries) (he.entries)
  obtain ⟨s1,F1,H1,R1_2,P1,K1⟩ := regStep ha H0 (loadOff 2 0 280) (by rw [hp];decide) (by rw [hp];rfl) 2 (by decide) (addr (a.offset))
    (by rw [loadField _ _ 2 0 280 (by rw [A0];exact C0),A0,V0])
    rfl rfl (rd e 0 (a.store+280)) (Event.mk.injEq .. |>.mpr ⟨H0.pc,H0.sp,congrArg (fun q => [DataAccess.mk false q 8]) A0,rfl⟩)
  have A1 : get s1 0 + 288 = addr (a.store+288) := by rw [((K1 0 (by decide) (by decide)).trans R0_0)];change addr _ + addr 288 = _;rw [addrSum]
  obtain ⟨C1,V1⟩ := H1.load (he.grantCount) (he.count)
  obtain ⟨s2,F2,H2,R2_3,P2,K2⟩ := regStep ha H1 (loadOff 3 0 288) (by rw [hp];decide) (by rw [hp];rfl) 3 (by decide) (addr (a.count))
    (by rw [loadField _ _ 3 0 288 (by rw [A1];exact C1),A1,V1])
    rfl rfl (rd e 1 (a.store+288)) (Event.mk.injEq .. |>.mpr ⟨H1.pc,H1.sp,congrArg (fun q => [DataAccess.mk false q 8]) A1,rfl⟩)
  obtain ⟨s3,F3,H3,R3_2,P3,K3⟩ := regStep ha H2 (regOp .ADD (r 2) (r 0) (r 2)) (by rw [hp];decide) (by rw [hp];rfl) 2 (by decide) (addr (row a 0))
    (by rw [addRegStep,((K2 0 (by decide) (by decide)).trans ((K1 0 (by decide) (by decide)).trans R0_0)),((K2 2 (by decide) (by decide)).trans R1_2),addrSum];simp only [row,record,Nat.mul_zero,Nat.add_zero])
    rfl rfl (quiet e 2) (Event.mk.injEq .. |>.mpr ⟨H2.pc,H2.sp,rfl,rfl⟩)
  obtain ⟨s4,F4,H4,R4_16,P4,K4⟩ := regStep ha H3 (movZ 16 296) (by rw [hp];decide) (by rw [hp];rfl) 16 (by decide) (296)
    (by exact movZStep _ _ 16 296)
    rfl rfl (quiet e 3) (Event.mk.injEq .. |>.mpr ⟨H3.pc,H3.sp,rfl,rfl⟩)
  obtain ⟨s5,F5,H5,R5_16,P5,K5⟩ := regStep ha H4 (movK 16 8) (by rw [hp];decide) (by rw [hp];rfl) 16 (by decide) (addr 524584)
    (by rw [insertHigh,R4_16];rfl)
    rfl rfl (quiet e 4) (Event.mk.injEq .. |>.mpr ⟨H4.pc,H4.sp,rfl,rfl⟩)
  have A5 : get s5 1 + get s5 16 = addr (field a) := by rw [((K5 1 (by decide) (by decide)).trans ((K4 1 (by decide) (by decide)).trans ((K3 1 (by decide) (by decide)).trans ((K2 1 (by decide) (by decide)).trans ((K1 1 (by decide) (by decide)).trans R0_1))))),R5_16,addrSum];unfold field;rw [hp];rfl
  obtain ⟨C5,V5⟩ := H5.load (he.grantValidators) (he.validators)
  obtain ⟨s6,F6,H6,R6_4,P6,K6⟩ := regStep ha H5 (getIndexed 4) (by rw [hp];decide) (by rw [hp];rfl) 4 (by decide) (addr (a.registry))
    (by rw [indexed _ _ 4 (by rw [A5];exact C5),A5,V5])
    rfl rfl (rd e 5 (field a)) (Event.mk.injEq .. |>.mpr ⟨H5.pc,H5.sp,by apply congrArg (fun q => [DataAccess.mk false q 8]);simp [evalAddrMode,extendVal];exact A5,rfl⟩)
  obtain ⟨s7,F7,H7,R7_16,P7,K7⟩ := regStep ha H6 (movZ 16 304) (by rw [hp];decide) (by rw [hp];rfl) 16 (by decide) (304)
    (by exact movZStep _ _ 16 304)
    rfl rfl (quiet e 6) (Event.mk.injEq .. |>.mpr ⟨H6.pc,H6.sp,rfl,rfl⟩)
  obtain ⟨s8,F8,H8,R8_16,P8,K8⟩ := regStep ha H7 (movK 16 8) (by rw [hp];decide) (by rw [hp];rfl) 16 (by decide) (addr 524592)
    (by rw [insertHigh,R7_16];rfl)
    rfl rfl (quiet e 7) (Event.mk.injEq .. |>.mpr ⟨H7.pc,H7.sp,rfl,rfl⟩)
  have A8 : get s8 1 + get s8 16 = addr (field a+8) := by rw [((K8 1 (by decide) (by decide)).trans ((K7 1 (by decide) (by decide)).trans ((K6 1 (by decide) (by decide)).trans ((K5 1 (by decide) (by decide)).trans ((K4 1 (by decide) (by decide)).trans ((K3 1 (by decide) (by decide)).trans ((K2 1 (by decide) (by decide)).trans ((K1 1 (by decide) (by decide)).trans R0_1)))))))),R8_16,addrSum];unfold field;rw [hp];rfl
  obtain ⟨C8,V8⟩ := H8.load (he.grantLength) (he.length)
  obtain ⟨s9,F9,H9,R9_5,P9,K9⟩ := regStep ha H8 (getIndexed 5) (by rw [hp];decide) (by rw [hp];rfl) 5 (by decide) (addr (a.size))
    (by rw [indexed _ _ 5 (by rw [A8];exact C8),A8,V8])
    rfl rfl (rd e 8 (field a+8)) (Event.mk.injEq .. |>.mpr ⟨H8.pc,H8.sp,by apply congrArg (fun q => [DataAccess.mk false q 8]);simp [evalAddrMode,extendVal];exact A8,rfl⟩)
  obtain ⟨s10,F10,H10,R10_4,P10,K10⟩ := regStep ha H9 (regOp .ADD (r 4) (r 1) (r 4)) (by rw [hp];decide) (by rw [hp];rfl) 4 (by decide) (addr (record a 0))
    (by rw [addRegStep,((K9 1 (by decide) (by decide)).trans ((K8 1 (by decide) (by decide)).trans ((K7 1 (by decide) (by decide)).trans ((K6 1 (by decide) (by decide)).trans ((K5 1 (by decide) (by decide)).trans ((K4 1 (by decide) (by decide)).trans ((K3 1 (by decide) (by decide)).trans ((K2 1 (by decide) (by decide)).trans ((K1 1 (by decide) (by decide)).trans R0_1))))))))),((K9 4 (by decide) (by decide)).trans ((K8 4 (by decide) (by decide)).trans ((K7 4 (by decide) (by decide)).trans R6_4))),addrSum];simp only [row,record,Nat.mul_zero,Nat.add_zero])
    rfl rfl (quiet e 9) (Event.mk.injEq .. |>.mpr ⟨H9.pc,H9.sp,rfl,rfl⟩)
  obtain ⟨s11,F11,H11,P11,K11⟩ := cmpReg ha H10 (cmp 5 3) (by rw [hp];decide) (by rw [hp];rfl) ((AddWithCarry64 (get s10 5) (~~~get s10 3) true).2)
    (by exact cmpStep _ _ _ _) rfl rfl (Event.mk.injEq .. |>.mpr ⟨H10.pc,H10.sp,rfl,rfl⟩)
  have B11 : ConditionHolds .HI s11.pstate = true := by
    have lim := he.bounds;rw [P11,condHI,((K10 5 (by decide) (by decide)).trans R9_5),((K10 3 (by decide) (by decide)).trans ((K9 3 (by decide) (by decide)).trans ((K8 3 (by decide) (by decide)).trans ((K7 3 (by decide) (by decide)).trans ((K6 3 (by decide) (by decide)).trans ((K5 3 (by decide) (by decide)).trans ((K4 3 (by decide) (by decide)).trans ((K3 3 (by decide) (by decide)).trans R2_3)))))))),addrVal (by omega),addrVal (by omega)];simp only [decide_eq_true_eq,decide_eq_false_iff_not];omega
  obtain ⟨s12,F12,H12,P12,K12⟩ := takeBranch ha H11 (.bCond .HI 264) (by rw [hp];decide) (by rw [hp];rfl) (physical a.preset 77)
    (by rw [condBranch _ _ .HI 264 true B11];change s11.setPC (s11.pc + 264) = _;rw [H11.pc,pcAt,BitVec.add_assoc,pcAt];rw [hp];rfl) rfl rfl (Event.mk.injEq .. |>.mpr ⟨H11.pc,H11.sp,rfl,rfl⟩)
  obtain ⟨f,walk,post⟩ := rest s12 H12
  exact ⟨f,F1 _ _ (F2 _ _ (F3 _ _ (F4 _ _ (F5 _ _ (F6 _ _ (F7 _ _ (F8 _ _ (F9 _ _ (F10 _ _ (F11 _ _ (F12 _ _ (walk)))))))))))),post⟩

private theorem shortStoreminimal (hp : a.preset = .minimal) (ha : admitted e m a) (he : Entry m a)
    (h0 : a.count < a.size)
    {tail : List Row} (rest : (W e m a) (.p16) tail) :
    (W e m a) (.p0) (shortStorePath .minimal .arm ++ tail) := by
  intro s0 H0 R0_0 R0_1
  change Ready e m a 0 s0 at H0
  rw [List.map_append];simp [shortStorePath,observe,physical,hp]
  have A0 : get s0 0 + 280 = addr (a.store+280) := by rw [R0_0];change addr _ + addr 280 = _;rw [addrSum]
  obtain ⟨C0,V0⟩ := H0.load (he.grantEntries) (he.entries)
  obtain ⟨s1,F1,H1,R1_2,P1,K1⟩ := regStep ha H0 (loadOff 2 0 280) (by rw [hp];decide) (by rw [hp];rfl) 2 (by decide) (addr (a.offset))
    (by rw [loadField _ _ 2 0 280 (by rw [A0];exact C0),A0,V0])
    rfl rfl (rd e 0 (a.store+280)) (Event.mk.injEq .. |>.mpr ⟨H0.pc,H0.sp,congrArg (fun q => [DataAccess.mk false q 8]) A0,rfl⟩)
  have A1 : get s1 0 + 288 = addr (a.store+288) := by rw [((K1 0 (by decide) (by decide)).trans R0_0)];change addr _ + addr 288 = _;rw [addrSum]
  obtain ⟨C1,V1⟩ := H1.load (he.grantCount) (he.count)
  obtain ⟨s2,F2,H2,R2_3,P2,K2⟩ := regStep ha H1 (loadOff 3 0 288) (by rw [hp];decide) (by rw [hp];rfl) 3 (by decide) (addr (a.count))
    (by rw [loadField _ _ 3 0 288 (by rw [A1];exact C1),A1,V1])
    rfl rfl (rd e 1 (a.store+288)) (Event.mk.injEq .. |>.mpr ⟨H1.pc,H1.sp,congrArg (fun q => [DataAccess.mk false q 8]) A1,rfl⟩)
  obtain ⟨s3,F3,H3,R3_2,P3,K3⟩ := regStep ha H2 (regOp .ADD (r 2) (r 0) (r 2)) (by rw [hp];decide) (by rw [hp];rfl) 2 (by decide) (addr (row a 0))
    (by rw [addRegStep,((K2 0 (by decide) (by decide)).trans ((K1 0 (by decide) (by decide)).trans R0_0)),((K2 2 (by decide) (by decide)).trans R1_2),addrSum];simp only [row,record,Nat.mul_zero,Nat.add_zero])
    rfl rfl (quiet e 2) (Event.mk.injEq .. |>.mpr ⟨H2.pc,H2.sp,rfl,rfl⟩)
  let s5 := s3
  have H5 : Ready e m a 3 s5 := H3
  have A5 : get s5 1 + 4392 = addr (field a) := by rw [((K3 1 (by decide) (by decide)).trans ((K2 1 (by decide) (by decide)).trans ((K1 1 (by decide) (by decide)).trans R0_1)))];change addr _ + addr 4392 = _;rw [addrSum];unfold field;rw [hp];rfl
  obtain ⟨C5,V5⟩ := H5.load (he.grantValidators) (he.validators)
  obtain ⟨s6,F6,H6,R6_4,P6,K6⟩ := regStep ha H5 (loadOff 4 1 4392) (by rw [hp];decide) (by rw [hp];rfl) 4 (by decide) (addr (a.registry))
    (by rw [loadField _ _ 4 1 4392 (by rw [A5];exact C5),A5,V5])
    rfl rfl (rd e 3 (field a)) (Event.mk.injEq .. |>.mpr ⟨H5.pc,H5.sp,congrArg (fun q => [DataAccess.mk false q 8]) A5,rfl⟩)
  let s8 := s6
  have H8 : Ready e m a 4 s8 := H6
  have A8 : get s8 1 + 4400 = addr (field a+8) := by rw [((K6 1 (by decide) (by decide)).trans ((K3 1 (by decide) (by decide)).trans ((K2 1 (by decide) (by decide)).trans ((K1 1 (by decide) (by decide)).trans R0_1))))];change addr _ + addr 4400 = _;rw [addrSum];unfold field;rw [hp];rfl
  obtain ⟨C8,V8⟩ := H8.load (he.grantLength) (he.length)
  obtain ⟨s9,F9,H9,R9_5,P9,K9⟩ := regStep ha H8 (loadOff 5 1 4400) (by rw [hp];decide) (by rw [hp];rfl) 5 (by decide) (addr (a.size))
    (by rw [loadField _ _ 5 1 4400 (by rw [A8];exact C8),A8,V8])
    rfl rfl (rd e 4 (field a+8)) (Event.mk.injEq .. |>.mpr ⟨H8.pc,H8.sp,congrArg (fun q => [DataAccess.mk false q 8]) A8,rfl⟩)
  obtain ⟨s10,F10,H10,R10_4,P10,K10⟩ := regStep ha H9 (regOp .ADD (r 4) (r 1) (r 4)) (by rw [hp];decide) (by rw [hp];rfl) 4 (by decide) (addr (record a 0))
    (by rw [addRegStep,((K9 1 (by decide) (by decide)).trans ((K6 1 (by decide) (by decide)).trans ((K3 1 (by decide) (by decide)).trans ((K2 1 (by decide) (by decide)).trans ((K1 1 (by decide) (by decide)).trans R0_1))))),((K9 4 (by decide) (by decide)).trans R6_4),addrSum];simp only [row,record,Nat.mul_zero,Nat.add_zero])
    rfl rfl (quiet e 5) (Event.mk.injEq .. |>.mpr ⟨H9.pc,H9.sp,rfl,rfl⟩)
  obtain ⟨s11,F11,H11,P11,K11⟩ := cmpReg ha H10 (cmp 5 3) (by rw [hp];decide) (by rw [hp];rfl) ((AddWithCarry64 (get s10 5) (~~~get s10 3) true).2)
    (by exact cmpStep _ _ _ _) rfl rfl (Event.mk.injEq .. |>.mpr ⟨H10.pc,H10.sp,rfl,rfl⟩)
  have B11 : ConditionHolds .HI s11.pstate = true := by
    have lim := he.bounds;rw [P11,condHI,((K10 5 (by decide) (by decide)).trans R9_5),((K10 3 (by decide) (by decide)).trans ((K9 3 (by decide) (by decide)).trans ((K6 3 (by decide) (by decide)).trans ((K3 3 (by decide) (by decide)).trans R2_3)))),addrVal (by omega),addrVal (by omega)];simp only [decide_eq_true_eq,decide_eq_false_iff_not];omega
  obtain ⟨s12,F12,H12,P12,K12⟩ := takeBranch ha H11 (.bCond .HI 264) (by rw [hp];decide) (by rw [hp];rfl) (physical a.preset 77)
    (by rw [condBranch _ _ .HI 264 true B11];change s11.setPC (s11.pc + 264) = _;rw [H11.pc,pcAt,BitVec.add_assoc,pcAt];rw [hp];rfl) rfl rfl (Event.mk.injEq .. |>.mpr ⟨H11.pc,H11.sp,rfl,rfl⟩)
  obtain ⟨f,walk,post⟩ := rest s12 H12
  exact ⟨f,F1 _ _ (F2 _ _ (F3 _ _ (F6 _ _ (F9 _ _ (F10 _ _ (F11 _ _ (F12 _ _ (walk)))))))),post⟩

private theorem hasRoommainnet (hp : a.preset = .mainnet) (ha : admitted e m a) (he : Entry m a)
    (h0 : a.size ≤ a.count)
    {tail : List Row} (rest : (W e m a) (.p1) tail) :
    (W e m a) (.p0) (hasRoomPath .mainnet .arm ++ tail) := by
  intro s0 H0 R0_0 R0_1
  change Ready e m a 0 s0 at H0
  rw [List.map_append];simp [hasRoomPath,observe,physical,hp]
  have A0 : get s0 0 + 280 = addr (a.store+280) := by rw [R0_0];change addr _ + addr 280 = _;rw [addrSum]
  obtain ⟨C0,V0⟩ := H0.load (he.grantEntries) (he.entries)
  obtain ⟨s1,F1,H1,R1_2,P1,K1⟩ := regStep ha H0 (loadOff 2 0 280) (by rw [hp];decide) (by rw [hp];rfl) 2 (by decide) (addr (a.offset))
    (by rw [loadField _ _ 2 0 280 (by rw [A0];exact C0),A0,V0])
    rfl rfl (rd e 0 (a.store+280)) (Event.mk.injEq .. |>.mpr ⟨H0.pc,H0.sp,congrArg (fun q => [DataAccess.mk false q 8]) A0,rfl⟩)
  have A1 : get s1 0 + 288 = addr (a.store+288) := by rw [((K1 0 (by decide) (by decide)).trans R0_0)];change addr _ + addr 288 = _;rw [addrSum]
  obtain ⟨C1,V1⟩ := H1.load (he.grantCount) (he.count)
  obtain ⟨s2,F2,H2,R2_3,P2,K2⟩ := regStep ha H1 (loadOff 3 0 288) (by rw [hp];decide) (by rw [hp];rfl) 3 (by decide) (addr (a.count))
    (by rw [loadField _ _ 3 0 288 (by rw [A1];exact C1),A1,V1])
    rfl rfl (rd e 1 (a.store+288)) (Event.mk.injEq .. |>.mpr ⟨H1.pc,H1.sp,congrArg (fun q => [DataAccess.mk false q 8]) A1,rfl⟩)
  obtain ⟨s3,F3,H3,R3_2,P3,K3⟩ := regStep ha H2 (regOp .ADD (r 2) (r 0) (r 2)) (by rw [hp];decide) (by rw [hp];rfl) 2 (by decide) (addr (row a 0))
    (by rw [addRegStep,((K2 0 (by decide) (by decide)).trans ((K1 0 (by decide) (by decide)).trans R0_0)),((K2 2 (by decide) (by decide)).trans R1_2),addrSum];simp only [row,record,Nat.mul_zero,Nat.add_zero])
    rfl rfl (quiet e 2) (Event.mk.injEq .. |>.mpr ⟨H2.pc,H2.sp,rfl,rfl⟩)
  obtain ⟨s4,F4,H4,R4_16,P4,K4⟩ := regStep ha H3 (movZ 16 296) (by rw [hp];decide) (by rw [hp];rfl) 16 (by decide) (296)
    (by exact movZStep _ _ 16 296)
    rfl rfl (quiet e 3) (Event.mk.injEq .. |>.mpr ⟨H3.pc,H3.sp,rfl,rfl⟩)
  obtain ⟨s5,F5,H5,R5_16,P5,K5⟩ := regStep ha H4 (movK 16 8) (by rw [hp];decide) (by rw [hp];rfl) 16 (by decide) (addr 524584)
    (by rw [insertHigh,R4_16];rfl)
    rfl rfl (quiet e 4) (Event.mk.injEq .. |>.mpr ⟨H4.pc,H4.sp,rfl,rfl⟩)
  have A5 : get s5 1 + get s5 16 = addr (field a) := by rw [((K5 1 (by decide) (by decide)).trans ((K4 1 (by decide) (by decide)).trans ((K3 1 (by decide) (by decide)).trans ((K2 1 (by decide) (by decide)).trans ((K1 1 (by decide) (by decide)).trans R0_1))))),R5_16,addrSum];unfold field;rw [hp];rfl
  obtain ⟨C5,V5⟩ := H5.load (he.grantValidators) (he.validators)
  obtain ⟨s6,F6,H6,R6_4,P6,K6⟩ := regStep ha H5 (getIndexed 4) (by rw [hp];decide) (by rw [hp];rfl) 4 (by decide) (addr (a.registry))
    (by rw [indexed _ _ 4 (by rw [A5];exact C5),A5,V5])
    rfl rfl (rd e 5 (field a)) (Event.mk.injEq .. |>.mpr ⟨H5.pc,H5.sp,by apply congrArg (fun q => [DataAccess.mk false q 8]);simp [evalAddrMode,extendVal];exact A5,rfl⟩)
  obtain ⟨s7,F7,H7,R7_16,P7,K7⟩ := regStep ha H6 (movZ 16 304) (by rw [hp];decide) (by rw [hp];rfl) 16 (by decide) (304)
    (by exact movZStep _ _ 16 304)
    rfl rfl (quiet e 6) (Event.mk.injEq .. |>.mpr ⟨H6.pc,H6.sp,rfl,rfl⟩)
  obtain ⟨s8,F8,H8,R8_16,P8,K8⟩ := regStep ha H7 (movK 16 8) (by rw [hp];decide) (by rw [hp];rfl) 16 (by decide) (addr 524592)
    (by rw [insertHigh,R7_16];rfl)
    rfl rfl (quiet e 7) (Event.mk.injEq .. |>.mpr ⟨H7.pc,H7.sp,rfl,rfl⟩)
  have A8 : get s8 1 + get s8 16 = addr (field a+8) := by rw [((K8 1 (by decide) (by decide)).trans ((K7 1 (by decide) (by decide)).trans ((K6 1 (by decide) (by decide)).trans ((K5 1 (by decide) (by decide)).trans ((K4 1 (by decide) (by decide)).trans ((K3 1 (by decide) (by decide)).trans ((K2 1 (by decide) (by decide)).trans ((K1 1 (by decide) (by decide)).trans R0_1)))))))),R8_16,addrSum];unfold field;rw [hp];rfl
  obtain ⟨C8,V8⟩ := H8.load (he.grantLength) (he.length)
  obtain ⟨s9,F9,H9,R9_5,P9,K9⟩ := regStep ha H8 (getIndexed 5) (by rw [hp];decide) (by rw [hp];rfl) 5 (by decide) (addr (a.size))
    (by rw [indexed _ _ 5 (by rw [A8];exact C8),A8,V8])
    rfl rfl (rd e 8 (field a+8)) (Event.mk.injEq .. |>.mpr ⟨H8.pc,H8.sp,by apply congrArg (fun q => [DataAccess.mk false q 8]);simp [evalAddrMode,extendVal];exact A8,rfl⟩)
  obtain ⟨s10,F10,H10,R10_4,P10,K10⟩ := regStep ha H9 (regOp .ADD (r 4) (r 1) (r 4)) (by rw [hp];decide) (by rw [hp];rfl) 4 (by decide) (addr (record a 0))
    (by rw [addRegStep,((K9 1 (by decide) (by decide)).trans ((K8 1 (by decide) (by decide)).trans ((K7 1 (by decide) (by decide)).trans ((K6 1 (by decide) (by decide)).trans ((K5 1 (by decide) (by decide)).trans ((K4 1 (by decide) (by decide)).trans ((K3 1 (by decide) (by decide)).trans ((K2 1 (by decide) (by decide)).trans ((K1 1 (by decide) (by decide)).trans R0_1))))))))),((K9 4 (by decide) (by decide)).trans ((K8 4 (by decide) (by decide)).trans ((K7 4 (by decide) (by decide)).trans R6_4))),addrSum];simp only [row,record,Nat.mul_zero,Nat.add_zero])
    rfl rfl (quiet e 9) (Event.mk.injEq .. |>.mpr ⟨H9.pc,H9.sp,rfl,rfl⟩)
  obtain ⟨s11,F11,H11,P11,K11⟩ := cmpReg ha H10 (cmp 5 3) (by rw [hp];decide) (by rw [hp];rfl) ((AddWithCarry64 (get s10 5) (~~~get s10 3) true).2)
    (by exact cmpStep _ _ _ _) rfl rfl (Event.mk.injEq .. |>.mpr ⟨H10.pc,H10.sp,rfl,rfl⟩)
  have B11 : ConditionHolds .HI s11.pstate = false := by
    have lim := he.bounds;rw [P11,condHI,((K10 5 (by decide) (by decide)).trans R9_5),((K10 3 (by decide) (by decide)).trans ((K9 3 (by decide) (by decide)).trans ((K8 3 (by decide) (by decide)).trans ((K7 3 (by decide) (by decide)).trans ((K6 3 (by decide) (by decide)).trans ((K5 3 (by decide) (by decide)).trans ((K4 3 (by decide) (by decide)).trans ((K3 3 (by decide) (by decide)).trans R2_3)))))))),addrVal (by omega),addrVal (by omega)];simp only [decide_eq_true_eq,decide_eq_false_iff_not];omega
  obtain ⟨s12,F12,H12,P12,K12⟩ := takeBranch ha H11 (.bCond .HI 264) (by rw [hp];decide) (by rw [hp];rfl) (physical a.preset 12)
    (by rw [condBranch _ _ .HI 264 false B11];change s11.setPC (s11.pc + 4) = _;rw [H11.pc,pcAt,BitVec.add_assoc,pcAt];rw [hp];rfl) rfl rfl (Event.mk.injEq .. |>.mpr ⟨H11.pc,H11.sp,rfl,rfl⟩)
  obtain ⟨f,walk,post⟩ := rest s12 H12
    ((K12 0).trans ((K11 0).trans ((K10 0 (by decide) (by decide)).trans ((K9 0 (by decide) (by decide)).trans ((K8 0 (by decide) (by decide)).trans ((K7 0 (by decide) (by decide)).trans ((K6 0 (by decide) (by decide)).trans ((K5 0 (by decide) (by decide)).trans ((K4 0 (by decide) (by decide)).trans ((K3 0 (by decide) (by decide)).trans ((K2 0 (by decide) (by decide)).trans ((K1 0 (by decide) (by decide)).trans R0_0))))))))))))
    ((K12 1).trans ((K11 1).trans ((K10 1 (by decide) (by decide)).trans ((K9 1 (by decide) (by decide)).trans ((K8 1 (by decide) (by decide)).trans ((K7 1 (by decide) (by decide)).trans ((K6 1 (by decide) (by decide)).trans ((K5 1 (by decide) (by decide)).trans ((K4 1 (by decide) (by decide)).trans ((K3 1 (by decide) (by decide)).trans ((K2 1 (by decide) (by decide)).trans ((K1 1 (by decide) (by decide)).trans R0_1))))))))))))
    ((K12 2).trans ((K11 2).trans ((K10 2 (by decide) (by decide)).trans ((K9 2 (by decide) (by decide)).trans ((K8 2 (by decide) (by decide)).trans ((K7 2 (by decide) (by decide)).trans ((K6 2 (by decide) (by decide)).trans ((K5 2 (by decide) (by decide)).trans ((K4 2 (by decide) (by decide)).trans R3_2)))))))))
    ((K12 3).trans ((K11 3).trans ((K10 3 (by decide) (by decide)).trans ((K9 3 (by decide) (by decide)).trans ((K8 3 (by decide) (by decide)).trans ((K7 3 (by decide) (by decide)).trans ((K6 3 (by decide) (by decide)).trans ((K5 3 (by decide) (by decide)).trans ((K4 3 (by decide) (by decide)).trans ((K3 3 (by decide) (by decide)).trans R2_3))))))))))
    ((K12 5).trans ((K11 5).trans ((K10 5 (by decide) (by decide)).trans R9_5)))
    ((K12 4).trans ((K11 4).trans R10_4))
  exact ⟨f,F1 _ _ (F2 _ _ (F3 _ _ (F4 _ _ (F5 _ _ (F6 _ _ (F7 _ _ (F8 _ _ (F9 _ _ (F10 _ _ (F11 _ _ (F12 _ _ (walk)))))))))))),post⟩

private theorem hasRoomminimal (hp : a.preset = .minimal) (ha : admitted e m a) (he : Entry m a)
    (h0 : a.size ≤ a.count)
    {tail : List Row} (rest : (W e m a) (.p1) tail) :
    (W e m a) (.p0) (hasRoomPath .minimal .arm ++ tail) := by
  intro s0 H0 R0_0 R0_1
  change Ready e m a 0 s0 at H0
  rw [List.map_append];simp [hasRoomPath,observe,physical,hp]
  have A0 : get s0 0 + 280 = addr (a.store+280) := by rw [R0_0];change addr _ + addr 280 = _;rw [addrSum]
  obtain ⟨C0,V0⟩ := H0.load (he.grantEntries) (he.entries)
  obtain ⟨s1,F1,H1,R1_2,P1,K1⟩ := regStep ha H0 (loadOff 2 0 280) (by rw [hp];decide) (by rw [hp];rfl) 2 (by decide) (addr (a.offset))
    (by rw [loadField _ _ 2 0 280 (by rw [A0];exact C0),A0,V0])
    rfl rfl (rd e 0 (a.store+280)) (Event.mk.injEq .. |>.mpr ⟨H0.pc,H0.sp,congrArg (fun q => [DataAccess.mk false q 8]) A0,rfl⟩)
  have A1 : get s1 0 + 288 = addr (a.store+288) := by rw [((K1 0 (by decide) (by decide)).trans R0_0)];change addr _ + addr 288 = _;rw [addrSum]
  obtain ⟨C1,V1⟩ := H1.load (he.grantCount) (he.count)
  obtain ⟨s2,F2,H2,R2_3,P2,K2⟩ := regStep ha H1 (loadOff 3 0 288) (by rw [hp];decide) (by rw [hp];rfl) 3 (by decide) (addr (a.count))
    (by rw [loadField _ _ 3 0 288 (by rw [A1];exact C1),A1,V1])
    rfl rfl (rd e 1 (a.store+288)) (Event.mk.injEq .. |>.mpr ⟨H1.pc,H1.sp,congrArg (fun q => [DataAccess.mk false q 8]) A1,rfl⟩)
  obtain ⟨s3,F3,H3,R3_2,P3,K3⟩ := regStep ha H2 (regOp .ADD (r 2) (r 0) (r 2)) (by rw [hp];decide) (by rw [hp];rfl) 2 (by decide) (addr (row a 0))
    (by rw [addRegStep,((K2 0 (by decide) (by decide)).trans ((K1 0 (by decide) (by decide)).trans R0_0)),((K2 2 (by decide) (by decide)).trans R1_2),addrSum];simp only [row,record,Nat.mul_zero,Nat.add_zero])
    rfl rfl (quiet e 2) (Event.mk.injEq .. |>.mpr ⟨H2.pc,H2.sp,rfl,rfl⟩)
  let s5 := s3
  have H5 : Ready e m a 3 s5 := H3
  have A5 : get s5 1 + 4392 = addr (field a) := by rw [((K3 1 (by decide) (by decide)).trans ((K2 1 (by decide) (by decide)).trans ((K1 1 (by decide) (by decide)).trans R0_1)))];change addr _ + addr 4392 = _;rw [addrSum];unfold field;rw [hp];rfl
  obtain ⟨C5,V5⟩ := H5.load (he.grantValidators) (he.validators)
  obtain ⟨s6,F6,H6,R6_4,P6,K6⟩ := regStep ha H5 (loadOff 4 1 4392) (by rw [hp];decide) (by rw [hp];rfl) 4 (by decide) (addr (a.registry))
    (by rw [loadField _ _ 4 1 4392 (by rw [A5];exact C5),A5,V5])
    rfl rfl (rd e 3 (field a)) (Event.mk.injEq .. |>.mpr ⟨H5.pc,H5.sp,congrArg (fun q => [DataAccess.mk false q 8]) A5,rfl⟩)
  let s8 := s6
  have H8 : Ready e m a 4 s8 := H6
  have A8 : get s8 1 + 4400 = addr (field a+8) := by rw [((K6 1 (by decide) (by decide)).trans ((K3 1 (by decide) (by decide)).trans ((K2 1 (by decide) (by decide)).trans ((K1 1 (by decide) (by decide)).trans R0_1))))];change addr _ + addr 4400 = _;rw [addrSum];unfold field;rw [hp];rfl
  obtain ⟨C8,V8⟩ := H8.load (he.grantLength) (he.length)
  obtain ⟨s9,F9,H9,R9_5,P9,K9⟩ := regStep ha H8 (loadOff 5 1 4400) (by rw [hp];decide) (by rw [hp];rfl) 5 (by decide) (addr (a.size))
    (by rw [loadField _ _ 5 1 4400 (by rw [A8];exact C8),A8,V8])
    rfl rfl (rd e 4 (field a+8)) (Event.mk.injEq .. |>.mpr ⟨H8.pc,H8.sp,congrArg (fun q => [DataAccess.mk false q 8]) A8,rfl⟩)
  obtain ⟨s10,F10,H10,R10_4,P10,K10⟩ := regStep ha H9 (regOp .ADD (r 4) (r 1) (r 4)) (by rw [hp];decide) (by rw [hp];rfl) 4 (by decide) (addr (record a 0))
    (by rw [addRegStep,((K9 1 (by decide) (by decide)).trans ((K6 1 (by decide) (by decide)).trans ((K3 1 (by decide) (by decide)).trans ((K2 1 (by decide) (by decide)).trans ((K1 1 (by decide) (by decide)).trans R0_1))))),((K9 4 (by decide) (by decide)).trans R6_4),addrSum];simp only [row,record,Nat.mul_zero,Nat.add_zero])
    rfl rfl (quiet e 5) (Event.mk.injEq .. |>.mpr ⟨H9.pc,H9.sp,rfl,rfl⟩)
  obtain ⟨s11,F11,H11,P11,K11⟩ := cmpReg ha H10 (cmp 5 3) (by rw [hp];decide) (by rw [hp];rfl) ((AddWithCarry64 (get s10 5) (~~~get s10 3) true).2)
    (by exact cmpStep _ _ _ _) rfl rfl (Event.mk.injEq .. |>.mpr ⟨H10.pc,H10.sp,rfl,rfl⟩)
  have B11 : ConditionHolds .HI s11.pstate = false := by
    have lim := he.bounds;rw [P11,condHI,((K10 5 (by decide) (by decide)).trans R9_5),((K10 3 (by decide) (by decide)).trans ((K9 3 (by decide) (by decide)).trans ((K6 3 (by decide) (by decide)).trans ((K3 3 (by decide) (by decide)).trans R2_3)))),addrVal (by omega),addrVal (by omega)];simp only [decide_eq_true_eq,decide_eq_false_iff_not];omega
  obtain ⟨s12,F12,H12,P12,K12⟩ := takeBranch ha H11 (.bCond .HI 264) (by rw [hp];decide) (by rw [hp];rfl) (physical a.preset 12)
    (by rw [condBranch _ _ .HI 264 false B11];change s11.setPC (s11.pc + 4) = _;rw [H11.pc,pcAt,BitVec.add_assoc,pcAt];rw [hp];rfl) rfl rfl (Event.mk.injEq .. |>.mpr ⟨H11.pc,H11.sp,rfl,rfl⟩)
  obtain ⟨f,walk,post⟩ := rest s12 H12
    ((K12 0).trans ((K11 0).trans ((K10 0 (by decide) (by decide)).trans ((K9 0 (by decide) (by decide)).trans ((K6 0 (by decide) (by decide)).trans ((K3 0 (by decide) (by decide)).trans ((K2 0 (by decide) (by decide)).trans ((K1 0 (by decide) (by decide)).trans R0_0))))))))
    ((K12 1).trans ((K11 1).trans ((K10 1 (by decide) (by decide)).trans ((K9 1 (by decide) (by decide)).trans ((K6 1 (by decide) (by decide)).trans ((K3 1 (by decide) (by decide)).trans ((K2 1 (by decide) (by decide)).trans ((K1 1 (by decide) (by decide)).trans R0_1))))))))
    ((K12 2).trans ((K11 2).trans ((K10 2 (by decide) (by decide)).trans ((K9 2 (by decide) (by decide)).trans ((K6 2 (by decide) (by decide)).trans R3_2)))))
    ((K12 3).trans ((K11 3).trans ((K10 3 (by decide) (by decide)).trans ((K9 3 (by decide) (by decide)).trans ((K6 3 (by decide) (by decide)).trans ((K3 3 (by decide) (by decide)).trans R2_3))))))
    ((K12 5).trans ((K11 5).trans ((K10 5 (by decide) (by decide)).trans R9_5)))
    ((K12 4).trans ((K11 4).trans R10_4))
  exact ⟨f,F1 _ _ (F2 _ _ (F3 _ _ (F6 _ _ (F9 _ _ (F10 _ _ (F11 _ _ (F12 _ _ (walk)))))))),post⟩

private theorem startSum (ha : admitted e m a) (he : Entry m a)
    {tail : List Row} (rest : (W e m a) (.p2 0) tail) :
    (W e m a) (.p1) (startSumPath .arm ++ tail) := by
  intro s12 H12 R12_0 R12_1 R12_2 R12_3 R12_5 R12_4
  have sh : (instrs a.preset)[physical a.preset 13]! = lsr 6 6 (if a.preset = .mainnet then 5 else 3) := by cases a.preset <;> rfl
  have A12 : get s12 1 + 48 = addr (a.state+48) := by rw [R12_1];change addr _ + addr 48 = _;rw [addrSum]
  obtain ⟨C12,V12⟩ := H12.load (he.grantSlot) (he.slot)
  obtain ⟨s13,F13,H13,R13_6,P13,K13⟩ := regStep ha H12 (loadOff 6 1 48) (by cases a.preset <;> decide) (by cases a.preset <;> rfl) 6 (by decide) (addr (a.slot.toNat))
    (by rw [loadField _ _ 6 1 48 (by rw [A12];exact C12),A12,V12])
    rfl rfl (rd e (physical a.preset 12) (a.state+48)) (Event.mk.injEq .. |>.mpr ⟨H12.pc,H12.sp,congrArg (fun q => [DataAccess.mk false q 8]) A12,rfl⟩)
  obtain ⟨s14,F14,H14,R14_6,P14,K14⟩ := regStep ha H13 (lsr 6 6 (if a.preset = .mainnet then 5 else 3)) (by cases a.preset <;> decide) sh 6 (by decide) (addr (now a))
    (by rw [lsrStep _ _ _ _ _ (by cases a.preset <;> decide)];change (put s13 6 (get s13 6 >>> (if a.preset = .mainnet then 5 else 3 : Nat))).advancePC = _;rw [R13_6,shiftSlot])
    rfl rfl (quiet e (physical a.preset 13)) (Event.mk.injEq .. |>.mpr ⟨H13.pc,H13.sp,rfl,rfl⟩)
  obtain ⟨s15,F15,H15,R15_7,P15,K15⟩ := regStep ha H14 (movZ 7 0) (by cases a.preset <;> decide) (by cases a.preset <;> rfl) 7 (by decide) (0)
    (by exact movZStep _ _ 7 0)
    rfl rfl (quiet e (physical a.preset 14)) (Event.mk.injEq .. |>.mpr ⟨H14.pc,H14.sp,rfl,rfl⟩)
  obtain ⟨s16,F16,H16,R16_8,P16,K16⟩ := regStep ha H15 (movZ 8 0) (by cases a.preset <;> decide) (by cases a.preset <;> rfl) 8 (by decide) (0)
    (by exact movZStep _ _ 8 0)
    rfl rfl (quiet e (physical a.preset 15)) (Event.mk.injEq .. |>.mpr ⟨H15.pc,H15.sp,rfl,rfl⟩)
  obtain ⟨s17,F17,H17,R17_9,P17,K17⟩ := regStep ha H16 (copyReg 9 4) (by cases a.preset <;> decide) (by cases a.preset <;> rfl) 9 (by decide) (addr (record a 0))
    (by rw [copyStep,((K16 4 (by decide) (by decide)).trans ((K15 4 (by decide) (by decide)).trans ((K14 4 (by decide) (by decide)).trans ((K13 4 (by decide) (by decide)).trans R12_4))))])
    rfl rfl (quiet e (physical a.preset 16)) (Event.mk.injEq .. |>.mpr ⟨H16.pc,H16.sp,rfl,rfl⟩)
  obtain ⟨f,walk,post⟩ := rest s17 H17
    ((K17 0 (by decide) (by decide)).trans ((K16 0 (by decide) (by decide)).trans ((K15 0 (by decide) (by decide)).trans ((K14 0 (by decide) (by decide)).trans ((K13 0 (by decide) (by decide)).trans R12_0)))))
    ((K17 2 (by decide) (by decide)).trans ((K16 2 (by decide) (by decide)).trans ((K15 2 (by decide) (by decide)).trans ((K14 2 (by decide) (by decide)).trans ((K13 2 (by decide) (by decide)).trans R12_2)))))
    ((K17 3 (by decide) (by decide)).trans ((K16 3 (by decide) (by decide)).trans ((K15 3 (by decide) (by decide)).trans ((K14 3 (by decide) (by decide)).trans ((K13 3 (by decide) (by decide)).trans R12_3)))))
    ((K17 5 (by decide) (by decide)).trans ((K16 5 (by decide) (by decide)).trans ((K15 5 (by decide) (by decide)).trans ((K14 5 (by decide) (by decide)).trans ((K13 5 (by decide) (by decide)).trans R12_5)))))
    ((K17 4 (by decide) (by decide)).trans ((K16 4 (by decide) (by decide)).trans ((K15 4 (by decide) (by decide)).trans ((K14 4 (by decide) (by decide)).trans ((K13 4 (by decide) (by decide)).trans R12_4)))))
    ((K17 6 (by decide) (by decide)).trans ((K16 6 (by decide) (by decide)).trans ((K15 6 (by decide) (by decide)).trans R14_6)))
    ((K17 8 (by decide) (by decide)).trans R16_8)
    ((K17 7 (by decide) (by decide)).trans ((K16 7 (by decide) (by decide)).trans R15_7))
    R17_9
  exact ⟨f,F13 _ _ (F14 _ _ (F15 _ _ (F16 _ _ (F17 _ _ (walk))))),post⟩

private theorem scan (ha : admitted e m a) (he : Entry m a) {i : Nat}
    (h0 : i < a.size)
    {tail : List Row} (rest : (W e m a) (.p3 i) tail) :
    (W e m a) (.p2 i) (scanPath i .arm ++ tail) := by
  intro s17 H17 R17_0 R17_2 R17_3 R17_5 R17_4 R17_6 R17_8 R17_7 R17_9
  obtain ⟨s18,F18,H18,P18,K18⟩ := cmpReg ha H17 (cmp 8 5) (by cases a.preset <;> decide) (by cases a.preset <;> rfl) ((AddWithCarry64 (get s17 8) (~~~get s17 5) true).2)
    (by exact cmpStep _ _ _ _) rfl rfl (Event.mk.injEq .. |>.mpr ⟨H17.pc,H17.sp,rfl,rfl⟩)
  have B18 : ConditionHolds .CS s18.pstate = false := by
    have lim := he.bounds;rw [P18,condCS,R17_8,R17_5,addrVal (by omega),addrVal (by omega)];simp only [decide_eq_true_eq,decide_eq_false_iff_not];omega
  obtain ⟨s19,F19,H19,P19,K19⟩ := takeBranch ha H18 (.bCond .CS 64) (by cases a.preset <;> decide) (by cases a.preset <;> rfl) (physical a.preset 19)
    (by rw [condBranch _ _ .CS 64 false B18];change s18.setPC (s18.pc + 4) = _;rw [H18.pc,pcAt,BitVec.add_assoc,pcAt];cases a.preset <;> rfl) rfl rfl (Event.mk.injEq .. |>.mpr ⟨H18.pc,H18.sp,rfl,rfl⟩)
  obtain ⟨f,walk,post⟩ := rest s19 H19
    ((K19 0).trans ((K18 0).trans R17_0))
    ((K19 2).trans ((K18 2).trans R17_2))
    ((K19 3).trans ((K18 3).trans R17_3))
    ((K19 5).trans ((K18 5).trans R17_5))
    ((K19 4).trans ((K18 4).trans R17_4))
    ((K19 6).trans ((K18 6).trans R17_6))
    ((K19 8).trans ((K18 8).trans R17_8))
    ((K19 7).trans ((K18 7).trans R17_7))
    ((K19 9).trans ((K18 9).trans R17_9))
  exact ⟨f,F18 _ _ (F19 _ _ (walk)),post⟩

private theorem scanned (ha : admitted e m a) (he : Entry m a)
    (_h0 : prefixSum a a.size < 2^64)
    {tail : List Row} (rest : (W e m a) (.p6) tail) :
    (W e m a) (.p2 a.size) (scannedPath .arm ++ tail) := by
  intro s17 H17 R17_0 R17_2 R17_3 R17_5 R17_4 R17_6 R17_8 R17_7 R17_9
  obtain ⟨s18,F18,H18,P18,K18⟩ := cmpReg ha H17 (cmp 8 5) (by cases a.preset <;> decide) (by cases a.preset <;> rfl) ((AddWithCarry64 (get s17 8) (~~~get s17 5) true).2)
    (by exact cmpStep _ _ _ _) rfl rfl (Event.mk.injEq .. |>.mpr ⟨H17.pc,H17.sp,rfl,rfl⟩)
  have B18 : ConditionHolds .CS s18.pstate = true := by
    have lim := he.bounds;rw [P18,condCS,R17_8,R17_5,addrVal (by omega)];simp only [decide_eq_true_eq,decide_eq_false_iff_not];omega
  obtain ⟨s19,F19,H19,P19,K19⟩ := takeBranch ha H18 (.bCond .CS 64) (by cases a.preset <;> decide) (by cases a.preset <;> rfl) (physical a.preset 34)
    (by rw [condBranch _ _ .CS 64 true B18];change s18.setPC (s18.pc + 64) = _;rw [H18.pc,pcAt,BitVec.add_assoc,pcAt];cases a.preset <;> rfl) rfl rfl (Event.mk.injEq .. |>.mpr ⟨H18.pc,H18.sp,rfl,rfl⟩)
  obtain ⟨f,walk,post⟩ := rest s19 H19
    ((K19 0).trans ((K18 0).trans R17_0))
    ((K19 2).trans ((K18 2).trans R17_2))
    ((K19 3).trans ((K18 3).trans R17_3))
    ((K19 5).trans ((K18 5).trans R17_5))
    ((K19 4).trans ((K18 4).trans R17_4))
    ((K19 6).trans ((K18 6).trans R17_6))
    ((K19 7).trans ((K18 7).trans R17_7))
  exact ⟨f,F18 _ _ (F19 _ _ (walk)),post⟩

private theorem checkActive (ha : admitted e m a) (he : Entry m a) {i : Nat}
    (h0 : i < a.size)
    {tail : List Row} (rest : (W e m a) (.p4 i) tail) :
    (W e m a) (.p3 i) (checkActivePath i .arm ++ tail) := by
  intro s19 H19 R19_0 R19_2 R19_3 R19_5 R19_4 R19_6 R19_8 R19_7 R19_9
  have frame : Frame m a m := ⟨fun _ _ => rfl⟩
  have A19 : get s19 9 + 104 = addr (record a i+104) := by rw [R19_9];change addr _ + addr 104 = _;rw [addrSum]
  obtain ⟨C19,V19⟩ := H19.load (he.grantActivation h0) ((frame.validator he h0 (p := 104) (by decide)).trans (he.activation i h0))
  obtain ⟨s20,F20,H20,R20_13,P20,K20⟩ := regStep ha H19 (loadOff 13 9 104) (by cases a.preset <;> decide) (by cases a.preset <;> rfl) 13 (by decide) (addr (act a i))
    (by rw [loadField _ _ 13 9 104 (by rw [A19];exact C19),A19,V19])
    rfl rfl (rd e (physical a.preset 19) (record a i+104)) (Event.mk.injEq .. |>.mpr ⟨H19.pc,H19.sp,congrArg (fun q => [DataAccess.mk false q 8]) A19,rfl⟩)
  have A20 : get s20 9 + 112 = addr (record a i+112) := by rw [((K20 9 (by decide) (by decide)).trans R19_9)];change addr _ + addr 112 = _;rw [addrSum]
  obtain ⟨C20,V20⟩ := H20.load (he.grantExiting h0) ((frame.validator he h0 (p := 112) (by decide)).trans (he.exiting i h0))
  obtain ⟨s21,F21,H21,R21_14,P21,K21⟩ := regStep ha H20 (loadOff 14 9 112) (by cases a.preset <;> decide) (by cases a.preset <;> rfl) 14 (by decide) (addr (stop a i))
    (by rw [loadField _ _ 14 9 112 (by rw [A20];exact C20),A20,V20])
    rfl rfl (rd e (physical a.preset 20) (record a i+112)) (Event.mk.injEq .. |>.mpr ⟨H20.pc,H20.sp,congrArg (fun q => [DataAccess.mk false q 8]) A20,rfl⟩)
  have A21 : get s21 9 + 88 = addr (record a i+88) := by rw [((K21 9 (by decide) (by decide)).trans ((K20 9 (by decide) (by decide)).trans R19_9))];change addr _ + addr 88 = _;rw [addrSum]
  obtain ⟨C21,V21⟩ := H21.byte (he.grantSlashed h0) (frame.byte he h0)
  obtain ⟨s22,F22,H22,R22_15,P22,K22⟩ := regStep ha H21 (readByte 9) (by cases a.preset <;> decide) (by cases a.preset <;> rfl) 15 (by decide) (addr (slash a i))
    (by rw [readSmall _ _ 9 (by rw [A21];exact C21),A21,V21])
    rfl rfl (observe e a (21,.slashed i)) (Event.mk.injEq .. |>.mpr ⟨H21.pc,H21.sp,congrArg (fun q => [DataAccess.mk false q 1]) A21,rfl⟩)
  obtain ⟨s23,F23,H23,P23,K23⟩ := cmpReg ha H22 (cmp 13 6) (by cases a.preset <;> decide) (by cases a.preset <;> rfl) ((AddWithCarry64 (get s22 13) (~~~get s22 6) true).2)
    (by exact cmpStep _ _ _ _) rfl rfl (Event.mk.injEq .. |>.mpr ⟨H22.pc,H22.sp,rfl,rfl⟩)
  obtain ⟨s24,F24,H24,P24,K24⟩ := cmpReg ha H23 (.condCompareReg .W64 true (r 6) (r 14) 2 .LS) (by cases a.preset <;> decide) (by cases a.preset <;> rfl) (if ConditionHolds .LS s23.pstate then (AddWithCarry64 (get s23 6) (~~~get s23 14) true).2 else PState.ofBits4 2)
    (by exact ccmp _ _) rfl rfl (Event.mk.injEq .. |>.mpr ⟨H23.pc,H23.sp,rfl,rfl⟩)
  obtain ⟨s25,F25,H25,R25_10,P25,K25⟩ := regStep ha H24 (.condSelect .W64 .CSINC (r 10) .xzr .xzr .CS) (by cases a.preset <;> decide) (by cases a.preset <;> rfl) 10 (by decide) (if ConditionHolds .CS s24.pstate then 0 else 1)
    (by exact chooseActive _ _)
    rfl rfl (quiet e (physical a.preset 24)) (Event.mk.injEq .. |>.mpr ⟨H24.pc,H24.sp,rfl,rfl⟩)
  obtain ⟨s26,F26,H26,P26,K26⟩ := cmpReg ha H25 (.addSubImm .W32 .SUBS .xzr (r 15) 0 false) (by cases a.preset <;> decide) (by cases a.preset <;> rfl) ((AddWithCarry32 ((get s25 15).truncate 32) (~~~0) true).2)
    (by exact cmpByte _ _) rfl rfl (Event.mk.injEq .. |>.mpr ⟨H25.pc,H25.sp,rfl,rfl⟩)
  obtain ⟨s27,F27,H27,R27_10,P27,K27⟩ := regStep ha H26 (.condSelect .W64 .CSEL (r 10) (r 10) .xzr .EQ) (by cases a.preset <;> decide) (by cases a.preset <;> rfl) 10 (by decide) (addr (mark a i))
    (by rw [keepActive,P26,((K25 15 (by decide) (by decide)).trans ((K24 15).trans ((K23 15).trans R22_15))),((K26 10).trans R25_10),P24,P23,((K23 6).trans ((K22 6 (by decide) (by decide)).trans ((K21 6 (by decide) (by decide)).trans ((K20 6 (by decide) (by decide)).trans R19_6)))),((K23 14).trans ((K22 14 (by decide) (by decide)).trans R21_14)),((K22 13 (by decide) (by decide)).trans ((K21 13 (by decide) (by decide)).trans R20_13)),((K22 6 (by decide) (by decide)).trans ((K21 6 (by decide) (by decide)).trans ((K20 6 (by decide) (by decide)).trans R19_6))),liveBit])
    rfl rfl (quiet e (physical a.preset 26)) (Event.mk.injEq .. |>.mpr ⟨H26.pc,H26.sp,rfl,rfl⟩)
  obtain ⟨f,walk,post⟩ := rest s27 H27
    ((K27 0 (by decide) (by decide)).trans ((K26 0).trans ((K25 0 (by decide) (by decide)).trans ((K24 0).trans ((K23 0).trans ((K22 0 (by decide) (by decide)).trans ((K21 0 (by decide) (by decide)).trans ((K20 0 (by decide) (by decide)).trans R19_0))))))))
    ((K27 2 (by decide) (by decide)).trans ((K26 2).trans ((K25 2 (by decide) (by decide)).trans ((K24 2).trans ((K23 2).trans ((K22 2 (by decide) (by decide)).trans ((K21 2 (by decide) (by decide)).trans ((K20 2 (by decide) (by decide)).trans R19_2))))))))
    ((K27 3 (by decide) (by decide)).trans ((K26 3).trans ((K25 3 (by decide) (by decide)).trans ((K24 3).trans ((K23 3).trans ((K22 3 (by decide) (by decide)).trans ((K21 3 (by decide) (by decide)).trans ((K20 3 (by decide) (by decide)).trans R19_3))))))))
    ((K27 5 (by decide) (by decide)).trans ((K26 5).trans ((K25 5 (by decide) (by decide)).trans ((K24 5).trans ((K23 5).trans ((K22 5 (by decide) (by decide)).trans ((K21 5 (by decide) (by decide)).trans ((K20 5 (by decide) (by decide)).trans R19_5))))))))
    ((K27 4 (by decide) (by decide)).trans ((K26 4).trans ((K25 4 (by decide) (by decide)).trans ((K24 4).trans ((K23 4).trans ((K22 4 (by decide) (by decide)).trans ((K21 4 (by decide) (by decide)).trans ((K20 4 (by decide) (by decide)).trans R19_4))))))))
    ((K27 6 (by decide) (by decide)).trans ((K26 6).trans ((K25 6 (by decide) (by decide)).trans ((K24 6).trans ((K23 6).trans ((K22 6 (by decide) (by decide)).trans ((K21 6 (by decide) (by decide)).trans ((K20 6 (by decide) (by decide)).trans R19_6))))))))
    ((K27 8 (by decide) (by decide)).trans ((K26 8).trans ((K25 8 (by decide) (by decide)).trans ((K24 8).trans ((K23 8).trans ((K22 8 (by decide) (by decide)).trans ((K21 8 (by decide) (by decide)).trans ((K20 8 (by decide) (by decide)).trans R19_8))))))))
    ((K27 7 (by decide) (by decide)).trans ((K26 7).trans ((K25 7 (by decide) (by decide)).trans ((K24 7).trans ((K23 7).trans ((K22 7 (by decide) (by decide)).trans ((K21 7 (by decide) (by decide)).trans ((K20 7 (by decide) (by decide)).trans R19_7))))))))
    ((K27 9 (by decide) (by decide)).trans ((K26 9).trans ((K25 9 (by decide) (by decide)).trans ((K24 9).trans ((K23 9).trans ((K22 9 (by decide) (by decide)).trans ((K21 9 (by decide) (by decide)).trans ((K20 9 (by decide) (by decide)).trans R19_9))))))))
    R27_10
  exact ⟨f,F20 _ _ (F21 _ _ (F22 _ _ (F23 _ _ (F24 _ _ (F25 _ _ (F26 _ _ (F27 _ _ (walk)))))))),post⟩

private theorem tagActive (ha : admitted e m a) (he : Entry m a) {i : Nat}
    (h0 : i < a.size)
    {tail : List Row} (rest : (W e m a) (.p11 i) tail) :
    (W e m a) (.p10 i) (tagActivePath i .arm ++ tail) := by
  intro b s48 H48 frame data R48_0 R48_2 R48_3 R48_5 R48_4 R48_6 R48_8 R48_12
  have A48 : get s48 4 + 104 = addr (record a i+104) := by rw [R48_4];change addr _ + addr 104 = _;rw [addrSum]
  obtain ⟨C48,V48⟩ := H48.load (he.grantActivation h0) ((frame.validator he h0 (p := 104) (by decide)).trans (he.activation i h0))
  obtain ⟨s49,F49,H49,R49_13,P49,K49⟩ := regStep ha H48 (loadOff 13 4 104) (by cases a.preset <;> decide) (by cases a.preset <;> rfl) 13 (by decide) (addr (act a i))
    (by rw [loadField _ _ 13 4 104 (by rw [A48];exact C48),A48,V48])
    rfl rfl (rd e (physical a.preset 48) (record a i+104)) (Event.mk.injEq .. |>.mpr ⟨H48.pc,H48.sp,congrArg (fun q => [DataAccess.mk false q 8]) A48,rfl⟩)
  have A49 : get s49 4 + 112 = addr (record a i+112) := by rw [((K49 4 (by decide) (by decide)).trans R48_4)];change addr _ + addr 112 = _;rw [addrSum]
  obtain ⟨C49,V49⟩ := H49.load (he.grantExiting h0) ((frame.validator he h0 (p := 112) (by decide)).trans (he.exiting i h0))
  obtain ⟨s50,F50,H50,R50_14,P50,K50⟩ := regStep ha H49 (loadOff 14 4 112) (by cases a.preset <;> decide) (by cases a.preset <;> rfl) 14 (by decide) (addr (stop a i))
    (by rw [loadField _ _ 14 4 112 (by rw [A49];exact C49),A49,V49])
    rfl rfl (rd e (physical a.preset 49) (record a i+112)) (Event.mk.injEq .. |>.mpr ⟨H49.pc,H49.sp,congrArg (fun q => [DataAccess.mk false q 8]) A49,rfl⟩)
  have A50 : get s50 4 + 88 = addr (record a i+88) := by rw [((K50 4 (by decide) (by decide)).trans ((K49 4 (by decide) (by decide)).trans R48_4))];change addr _ + addr 88 = _;rw [addrSum]
  obtain ⟨C50,V50⟩ := H50.byte (he.grantSlashed h0) (frame.byte he h0)
  obtain ⟨s51,F51,H51,R51_15,P51,K51⟩ := regStep ha H50 (readByte 4) (by cases a.preset <;> decide) (by cases a.preset <;> rfl) 15 (by decide) (addr (slash a i))
    (by rw [readSmall _ _ 4 (by rw [A50];exact C50),A50,V50])
    rfl rfl (observe e a (50,.slashed i)) (Event.mk.injEq .. |>.mpr ⟨H50.pc,H50.sp,congrArg (fun q => [DataAccess.mk false q 1]) A50,rfl⟩)
  obtain ⟨s52,F52,H52,P52,K52⟩ := cmpReg ha H51 (cmp 13 6) (by cases a.preset <;> decide) (by cases a.preset <;> rfl) ((AddWithCarry64 (get s51 13) (~~~get s51 6) true).2)
    (by exact cmpStep _ _ _ _) rfl rfl (Event.mk.injEq .. |>.mpr ⟨H51.pc,H51.sp,rfl,rfl⟩)
  obtain ⟨s53,F53,H53,P53,K53⟩ := cmpReg ha H52 (.condCompareReg .W64 true (r 6) (r 14) 2 .LS) (by cases a.preset <;> decide) (by cases a.preset <;> rfl) (if ConditionHolds .LS s52.pstate then (AddWithCarry64 (get s52 6) (~~~get s52 14) true).2 else PState.ofBits4 2)
    (by exact ccmp _ _) rfl rfl (Event.mk.injEq .. |>.mpr ⟨H52.pc,H52.sp,rfl,rfl⟩)
  obtain ⟨s54,F54,H54,R54_10,P54,K54⟩ := regStep ha H53 (.condSelect .W64 .CSINC (r 10) .xzr .xzr .CS) (by cases a.preset <;> decide) (by cases a.preset <;> rfl) 10 (by decide) (if ConditionHolds .CS s53.pstate then 0 else 1)
    (by exact chooseActive _ _)
    rfl rfl (quiet e (physical a.preset 53)) (Event.mk.injEq .. |>.mpr ⟨H53.pc,H53.sp,rfl,rfl⟩)
  obtain ⟨s55,F55,H55,P55,K55⟩ := cmpReg ha H54 (.addSubImm .W32 .SUBS .xzr (r 15) 0 false) (by cases a.preset <;> decide) (by cases a.preset <;> rfl) ((AddWithCarry32 ((get s54 15).truncate 32) (~~~0) true).2)
    (by exact cmpByte _ _) rfl rfl (Event.mk.injEq .. |>.mpr ⟨H54.pc,H54.sp,rfl,rfl⟩)
  obtain ⟨s56,F56,H56,R56_10,P56,K56⟩ := regStep ha H55 (.condSelect .W64 .CSEL (r 10) (r 10) .xzr .EQ) (by cases a.preset <;> decide) (by cases a.preset <;> rfl) 10 (by decide) (addr (mark a i))
    (by rw [keepActive,P55,((K54 15 (by decide) (by decide)).trans ((K53 15).trans ((K52 15).trans R51_15))),((K55 10).trans R54_10),P53,P52,((K52 6).trans ((K51 6 (by decide) (by decide)).trans ((K50 6 (by decide) (by decide)).trans ((K49 6 (by decide) (by decide)).trans R48_6)))),((K52 14).trans ((K51 14 (by decide) (by decide)).trans R50_14)),((K51 13 (by decide) (by decide)).trans ((K50 13 (by decide) (by decide)).trans R49_13)),((K51 6 (by decide) (by decide)).trans ((K50 6 (by decide) (by decide)).trans ((K49 6 (by decide) (by decide)).trans R48_6))),liveBit])
    rfl rfl (quiet e (physical a.preset 55)) (Event.mk.injEq .. |>.mpr ⟨H55.pc,H55.sp,rfl,rfl⟩)
  obtain ⟨f,walk,post⟩ := rest b s56 H56 frame data
    ((K56 0 (by decide) (by decide)).trans ((K55 0).trans ((K54 0 (by decide) (by decide)).trans ((K53 0).trans ((K52 0).trans ((K51 0 (by decide) (by decide)).trans ((K50 0 (by decide) (by decide)).trans ((K49 0 (by decide) (by decide)).trans R48_0))))))))
    ((K56 2 (by decide) (by decide)).trans ((K55 2).trans ((K54 2 (by decide) (by decide)).trans ((K53 2).trans ((K52 2).trans ((K51 2 (by decide) (by decide)).trans ((K50 2 (by decide) (by decide)).trans ((K49 2 (by decide) (by decide)).trans R48_2))))))))
    ((K56 3 (by decide) (by decide)).trans ((K55 3).trans ((K54 3 (by decide) (by decide)).trans ((K53 3).trans ((K52 3).trans ((K51 3 (by decide) (by decide)).trans ((K50 3 (by decide) (by decide)).trans ((K49 3 (by decide) (by decide)).trans R48_3))))))))
    ((K56 5 (by decide) (by decide)).trans ((K55 5).trans ((K54 5 (by decide) (by decide)).trans ((K53 5).trans ((K52 5).trans ((K51 5 (by decide) (by decide)).trans ((K50 5 (by decide) (by decide)).trans ((K49 5 (by decide) (by decide)).trans R48_5))))))))
    ((K56 4 (by decide) (by decide)).trans ((K55 4).trans ((K54 4 (by decide) (by decide)).trans ((K53 4).trans ((K52 4).trans ((K51 4 (by decide) (by decide)).trans ((K50 4 (by decide) (by decide)).trans ((K49 4 (by decide) (by decide)).trans R48_4))))))))
    ((K56 6 (by decide) (by decide)).trans ((K55 6).trans ((K54 6 (by decide) (by decide)).trans ((K53 6).trans ((K52 6).trans ((K51 6 (by decide) (by decide)).trans ((K50 6 (by decide) (by decide)).trans ((K49 6 (by decide) (by decide)).trans R48_6))))))))
    R56_10
    ((K56 8 (by decide) (by decide)).trans ((K55 8).trans ((K54 8 (by decide) (by decide)).trans ((K53 8).trans ((K52 8).trans ((K51 8 (by decide) (by decide)).trans ((K50 8 (by decide) (by decide)).trans ((K49 8 (by decide) (by decide)).trans R48_8))))))))
    ((K56 12 (by decide) (by decide)).trans ((K55 12).trans ((K54 12 (by decide) (by decide)).trans ((K53 12).trans ((K52 12).trans ((K51 12 (by decide) (by decide)).trans ((K50 12 (by decide) (by decide)).trans ((K49 12 (by decide) (by decide)).trans R48_12))))))))
  exact ⟨f,F49 _ _ (F50 _ _ (F51 _ _ (F52 _ _ (F53 _ _ (F54 _ _ (F55 _ _ (F56 _ _ (walk)))))))),post⟩

private theorem skip (ha : admitted e m a) (_he : Entry m a) {i : Nat}
    (h0 : live a i = false)
    {tail : List Row} (rest : (W e m a) (.p5 i) tail) :
    (W e m a) (.p4 i) (skipPath i .arm ++ tail) := by
  intro s27 H27 R27_0 R27_2 R27_3 R27_5 R27_4 R27_6 R27_8 R27_7 R27_9 R27_10
  have add : prefixSum a (i+1) = prefixSum a i := by simp [prefixSum,weight,h0]
  have B27 : ((get s27 10 != 0) == false) = true := by
    rw [R27_10,mark,h0];rfl
  obtain ⟨s28,F28,H28,P28,K28⟩ := takeBranch ha H27 (.cbz .W64 false (r 10) 16) (by cases a.preset <;> decide) (by cases a.preset <;> rfl) (physical a.preset 31)
    (by rw [zeroBranch _ _ false 10 16 true B27];change s27.setPC (s27.pc + 16) = _;rw [H27.pc,pcAt,BitVec.add_assoc,pcAt];cases a.preset <;> rfl) rfl rfl (Event.mk.injEq .. |>.mpr ⟨H27.pc,H27.sp,rfl,rfl⟩)
  obtain ⟨f,walk,post⟩ := rest s28 H28
    ((K28 0).trans R27_0)
    ((K28 2).trans R27_2)
    ((K28 3).trans R27_3)
    ((K28 5).trans R27_5)
    ((K28 4).trans R27_4)
    ((K28 6).trans R27_6)
    ((K28 8).trans R27_8)
    (by rw [add];exact ((K28 7).trans R27_7))
    ((K28 9).trans R27_9)
  exact ⟨f,F28 _ _ (walk),post⟩

private theorem includeBalance (ha : admitted e m a) (he : Entry m a) {i : Nat}
    (h0 : i < a.size) (h1 : live a i = true) (h2 : prefixSum a (i+1) < 2^64)
    {tail : List Row} (rest : (W e m a) (.p5 i) tail) :
    (W e m a) (.p4 i) (includeBalancePath i .arm ++ tail) := by
  intro s27 H27 R27_0 R27_2 R27_3 R27_5 R27_4 R27_6 R27_8 R27_7 R27_9 R27_10
  have add : prefixSum a (i+1) = prefixSum a i + bal a i := by simp [prefixSum,weight,h1,bal]
  have B27 : ((get s27 10 != 0) == false) = false := by
    rw [R27_10,mark,h1];rfl
  obtain ⟨s28,F28,H28,P28,K28⟩ := takeBranch ha H27 (.cbz .W64 false (r 10) 16) (by cases a.preset <;> decide) (by cases a.preset <;> rfl) (physical a.preset 28)
    (by rw [zeroBranch _ _ false 10 16 false B27];change s27.setPC (s27.pc + 4) = _;rw [H27.pc,pcAt,BitVec.add_assoc,pcAt];cases a.preset <;> rfl) rfl rfl (Event.mk.injEq .. |>.mpr ⟨H27.pc,H27.sp,rfl,rfl⟩)
  have A28 : get s28 9 + 80 = addr (record a i+80) := by rw [((K28 9).trans R27_9)];change addr _ + addr 80 = _;rw [addrSum]
  obtain ⟨C28,V28⟩ := H28.load (he.grantBalance h0) (he.balance i h0)
  obtain ⟨s29,F29,H29,R29_11,P29,K29⟩ := regStep ha H28 (loadOff 11 9 80) (by cases a.preset <;> decide) (by cases a.preset <;> rfl) 11 (by decide) (addr (bal a i))
    (by rw [loadField _ _ 11 9 80 (by rw [A28];exact C28),A28,V28])
    rfl rfl (rd e (physical a.preset 28) (record a i+80)) (Event.mk.injEq .. |>.mpr ⟨H28.pc,H28.sp,congrArg (fun q => [DataAccess.mk false q 8]) A28,rfl⟩)
  let ps := (AddWithCarry64 (get s29 7) (get s29 11) false).2
  let s30 := ((put s29 7 (get s29 7 + get s29 11)).setPState ps).advancePC
  have F30 : Fragment e s29 s30 (quiet e (physical a.preset 29)) := by
    apply one (i := ⟨physical a.preset 29, by cases a.preset <;> decide⟩) ha.1 H29.loaded H29.running H29.pc
    all_goals rw [show (instrs a.preset)[(⟨physical a.preset 29, by cases a.preset <;> decide⟩ : Fin (words a.preset).size).val]! = regOp .ADDS (r 7) (r 7) (r 11) by cases a.preset <;> rfl]
    · rfl
    · rfl
    · exact addFlags _ _
    · exact (Event.mk.injEq .. |>.mpr ⟨H29.pc,H29.sp,rfl,rfl⟩)
  have H30 : Ready e m a (physical a.preset 30) s30 :=
    ((H29.assign 7 (by decide) _).ps ps).inc
  have carry : s30.pstate = (AddWithCarry64 (addr (prefixSum a i)) (addr (bal a i)) false).2 := by
    change ps = _
    unfold ps
    rw [((K29 7 (by decide) (by decide)).trans ((K28 7).trans R27_7)),R29_11]
  have R30_7 : get s30 7 = addr (prefixSum a (i+1)) := by
    unfold s30
    rw [getNext,getPS,getPutSame _ _ _ (by decide),((K29 7 (by decide) (by decide)).trans ((K28 7).trans R27_7)),R29_11,add,addrSum]
  have K30 (k : Nat) (hne : BitVec.ofNat 5 k ≠ 7#5) : get s30 k = get s29 k := by
    unfold s30
    rw [getNext,getPS,getPutOther _ _ _ _ hne]
  have B30 : ConditionHolds .CS s30.pstate = false := by
    change s30.pstate.c = _;rw [carry,addWithCarry64_false_c,addrVal (by rw [add] at h2;omega : prefixSum a i < 2^64),addrVal (UInt64.toNat_lt _)];rw [add] at h2; unfold bal at h2;simp only [decide_eq_true_eq,decide_eq_false_iff_not];omega
  obtain ⟨s31,F31,H31,P31,K31⟩ := takeBranch ha H30 (.bCond .CS 180) (by cases a.preset <;> decide) (by cases a.preset <;> rfl) (physical a.preset 31)
    (by rw [condBranch _ _ .CS 180 false B30];change s30.setPC (s30.pc + 4) = _;rw [H30.pc,pcAt,BitVec.add_assoc,pcAt];cases a.preset <;> rfl) rfl rfl (Event.mk.injEq .. |>.mpr ⟨H30.pc,H30.sp,rfl,rfl⟩)
  obtain ⟨f,walk,post⟩ := rest s31 H31
    ((K31 0).trans ((K30 0 (by decide)).trans ((K29 0 (by decide) (by decide)).trans ((K28 0).trans R27_0))))
    ((K31 2).trans ((K30 2 (by decide)).trans ((K29 2 (by decide) (by decide)).trans ((K28 2).trans R27_2))))
    ((K31 3).trans ((K30 3 (by decide)).trans ((K29 3 (by decide) (by decide)).trans ((K28 3).trans R27_3))))
    ((K31 5).trans ((K30 5 (by decide)).trans ((K29 5 (by decide) (by decide)).trans ((K28 5).trans R27_5))))
    ((K31 4).trans ((K30 4 (by decide)).trans ((K29 4 (by decide) (by decide)).trans ((K28 4).trans R27_4))))
    ((K31 6).trans ((K30 6 (by decide)).trans ((K29 6 (by decide) (by decide)).trans ((K28 6).trans R27_6))))
    ((K31 8).trans ((K30 8 (by decide)).trans ((K29 8 (by decide) (by decide)).trans ((K28 8).trans R27_8))))
    ((K31 7).trans R30_7)
    ((K31 9).trans ((K30 9 (by decide)).trans ((K29 9 (by decide) (by decide)).trans ((K28 9).trans R27_9))))
  exact ⟨f,F28 _ _ (F29 _ _ (F30 _ _ (F31 _ _ (walk)))),post⟩

private theorem overflow (ha : admitted e m a) (he : Entry m a) {i : Nat}
    (h0 : i < a.size) (h1 : live a i = true) (h2 : prefixSum a i < 2^64) (h3 : 2^64 ≤ prefixSum a (i+1))
    {tail : List Row} (rest : (W e m a) (.p15) tail) :
    (W e m a) (.p4 i) (overflowPath i .arm ++ tail) := by
  intro s27 H27 R27_0 R27_2 R27_3 R27_5 R27_4 R27_6 R27_8 R27_7 R27_9 R27_10
  have add : prefixSum a (i+1) = prefixSum a i + bal a i := by simp [prefixSum,weight,h1,bal]
  have B27 : ((get s27 10 != 0) == false) = false := by
    rw [R27_10,mark,h1];rfl
  obtain ⟨s28,F28,H28,P28,K28⟩ := takeBranch ha H27 (.cbz .W64 false (r 10) 16) (by cases a.preset <;> decide) (by cases a.preset <;> rfl) (physical a.preset 28)
    (by rw [zeroBranch _ _ false 10 16 false B27];change s27.setPC (s27.pc + 4) = _;rw [H27.pc,pcAt,BitVec.add_assoc,pcAt];cases a.preset <;> rfl) rfl rfl (Event.mk.injEq .. |>.mpr ⟨H27.pc,H27.sp,rfl,rfl⟩)
  have A28 : get s28 9 + 80 = addr (record a i+80) := by rw [((K28 9).trans R27_9)];change addr _ + addr 80 = _;rw [addrSum]
  obtain ⟨C28,V28⟩ := H28.load (he.grantBalance h0) (he.balance i h0)
  obtain ⟨s29,F29,H29,R29_11,P29,K29⟩ := regStep ha H28 (loadOff 11 9 80) (by cases a.preset <;> decide) (by cases a.preset <;> rfl) 11 (by decide) (addr (bal a i))
    (by rw [loadField _ _ 11 9 80 (by rw [A28];exact C28),A28,V28])
    rfl rfl (rd e (physical a.preset 28) (record a i+80)) (Event.mk.injEq .. |>.mpr ⟨H28.pc,H28.sp,congrArg (fun q => [DataAccess.mk false q 8]) A28,rfl⟩)
  let ps := (AddWithCarry64 (get s29 7) (get s29 11) false).2
  let s30 := ((put s29 7 (get s29 7 + get s29 11)).setPState ps).advancePC
  have F30 : Fragment e s29 s30 (quiet e (physical a.preset 29)) := by
    apply one (i := ⟨physical a.preset 29, by cases a.preset <;> decide⟩) ha.1 H29.loaded H29.running H29.pc
    all_goals rw [show (instrs a.preset)[(⟨physical a.preset 29, by cases a.preset <;> decide⟩ : Fin (words a.preset).size).val]! = regOp .ADDS (r 7) (r 7) (r 11) by cases a.preset <;> rfl]
    · rfl
    · rfl
    · exact addFlags _ _
    · exact (Event.mk.injEq .. |>.mpr ⟨H29.pc,H29.sp,rfl,rfl⟩)
  have H30 : Ready e m a (physical a.preset 30) s30 :=
    ((H29.assign 7 (by decide) _).ps ps).inc
  have carry : s30.pstate = (AddWithCarry64 (addr (prefixSum a i)) (addr (bal a i)) false).2 := by
    change ps = _
    unfold ps
    rw [((K29 7 (by decide) (by decide)).trans ((K28 7).trans R27_7)),R29_11]
  have B30 : ConditionHolds .CS s30.pstate = true := by
    change s30.pstate.c = _;rw [carry,addWithCarry64_false_c,addrVal h2,addrVal (UInt64.toNat_lt _)];rw [add] at h3; unfold bal at h3;simp only [decide_eq_true_eq,decide_eq_false_iff_not];omega
  obtain ⟨s31,F31,H31,P31,K31⟩ := takeBranch ha H30 (.bCond .CS 180) (by cases a.preset <;> decide) (by cases a.preset <;> rfl) (physical a.preset 75)
    (by rw [condBranch _ _ .CS 180 true B30];change s30.setPC (s30.pc + 180) = _;rw [H30.pc,pcAt,BitVec.add_assoc,pcAt];cases a.preset <;> rfl) rfl rfl (Event.mk.injEq .. |>.mpr ⟨H30.pc,H30.sp,rfl,rfl⟩)
  obtain ⟨f,walk,post⟩ := rest s31 H31
  exact ⟨f,F28 _ _ (F29 _ _ (F30 _ _ (F31 _ _ (walk)))),post⟩

private theorem advanceSum (ha : admitted e m a) (_he : Entry m a) {i : Nat}
    {tail : List Row} (rest : (W e m a) (.p2 (i+1)) tail) :
    (W e m a) (.p5 i) (advanceSumPath i .arm ++ tail) := by
  intro s31 H31 R31_0 R31_2 R31_3 R31_5 R31_4 R31_6 R31_8 R31_7 R31_9
  obtain ⟨s32,F32,H32,R32_9,P32,K32⟩ := regStep ha H31 (immOp .ADD 9 9 128) (by cases a.preset <;> decide) (by cases a.preset <;> rfl) 9 (by decide) (addr (record a (i+1)))
    (by rw [incStep,R31_9];change (put s31 9 (addr _ + addr 128)).advancePC = _;rw [addrSum];simp only [row,record,Nat.mul_succ,Nat.add_assoc])
    rfl rfl (quiet e (physical a.preset 31)) (Event.mk.injEq .. |>.mpr ⟨H31.pc,H31.sp,rfl,rfl⟩)
  obtain ⟨s33,F33,H33,R33_8,P33,K33⟩ := regStep ha H32 (immOp .ADD 8 8 1) (by cases a.preset <;> decide) (by cases a.preset <;> rfl) 8 (by decide) (addr (i+1))
    (by rw [incStep,((K32 8 (by decide) (by decide)).trans R31_8)];change (put s32 8 (addr _ + addr 1)).advancePC = _;rw [addrSum])
    rfl rfl (quiet e (physical a.preset 32)) (Event.mk.injEq .. |>.mpr ⟨H32.pc,H32.sp,rfl,rfl⟩)
  obtain ⟨s34,F34,H34,P34,K34⟩ := takeBranch ha H33 (.b (-64)) (by cases a.preset <;> decide) (by cases a.preset <;> rfl) (physical a.preset 17)
    (by change s33.setPC (s33.pc + (-64)) = _;rw [H33.pc,pcAt,BitVec.add_assoc,pcAt];cases a.preset <;> rfl) rfl rfl (Event.mk.injEq .. |>.mpr ⟨H33.pc,H33.sp,rfl,rfl⟩)
  obtain ⟨f,walk,post⟩ := rest s34 H34
    ((K34 0).trans ((K33 0 (by decide) (by decide)).trans ((K32 0 (by decide) (by decide)).trans R31_0)))
    ((K34 2).trans ((K33 2 (by decide) (by decide)).trans ((K32 2 (by decide) (by decide)).trans R31_2)))
    ((K34 3).trans ((K33 3 (by decide) (by decide)).trans ((K32 3 (by decide) (by decide)).trans R31_3)))
    ((K34 5).trans ((K33 5 (by decide) (by decide)).trans ((K32 5 (by decide) (by decide)).trans R31_5)))
    ((K34 4).trans ((K33 4 (by decide) (by decide)).trans ((K32 4 (by decide) (by decide)).trans R31_4)))
    ((K34 6).trans ((K33 6 (by decide) (by decide)).trans ((K32 6 (by decide) (by decide)).trans R31_6)))
    ((K34 8).trans R33_8)
    ((K34 7).trans ((K33 7 (by decide) (by decide)).trans ((K32 7 (by decide) (by decide)).trans R31_7)))
    ((K34 9).trans ((K33 9 (by decide) (by decide)).trans R32_9))
  exact ⟨f,F32 _ _ (F33 _ _ (F34 _ _ (walk))),post⟩

private theorem useFloor (ha : admitted e m a) (_he : Entry m a)
    (h0 : prefixSum a a.size < 1000000000)
    {tail : List Row} (rest : (W e m a) (.p7) tail) :
    (W e m a) (.p6) (useFloorPath .arm ++ tail) := by
  intro s34 H34 R34_0 R34_2 R34_3 R34_5 R34_4 R34_6 R34_7
  obtain ⟨s35,F35,H35,R35_9,P35,K35⟩ := regStep ha H34 (movZ 9 51712) (by cases a.preset <;> decide) (by cases a.preset <;> rfl) 9 (by decide) (51712)
    (by exact movZStep _ _ 9 51712)
    rfl rfl (quiet e (physical a.preset 34)) (Event.mk.injEq .. |>.mpr ⟨H34.pc,H34.sp,rfl,rfl⟩)
  obtain ⟨s36,F36,H36,R36_9,P36,K36⟩ := regStep ha H35 (movK 9 15258) (by cases a.preset <;> decide) (by cases a.preset <;> rfl) 9 (by decide) (addr 1000000000)
    (by rw [insertHigh,R35_9];rfl)
    rfl rfl (quiet e (physical a.preset 35)) (Event.mk.injEq .. |>.mpr ⟨H35.pc,H35.sp,rfl,rfl⟩)
  obtain ⟨s37,F37,H37,P37,K37⟩ := cmpReg ha H36 (cmp 7 9) (by cases a.preset <;> decide) (by cases a.preset <;> rfl) ((AddWithCarry64 (get s36 7) (~~~get s36 9) true).2)
    (by exact cmpStep _ _ _ _) rfl rfl (Event.mk.injEq .. |>.mpr ⟨H36.pc,H36.sp,rfl,rfl⟩)
  obtain ⟨s38,F38,H38,R38_7,P38,K38⟩ := regStep ha H37 (.condSelect .W64 .CSEL (r 7) (r 7) (r 9) .CS) (by cases a.preset <;> decide) (by cases a.preset <;> rfl) 7 (by decide) (addr (total a))
    (by rw [chooseMax,P37,condCS,((K37 7).trans ((K36 7 (by decide) (by decide)).trans ((K35 7 (by decide) (by decide)).trans R34_7))),((K37 9).trans R36_9),((K36 7 (by decide) (by decide)).trans ((K35 7 (by decide) (by decide)).trans R34_7)),R36_9,addrVal (by decide : 1000000000 < 2^64),addrVal (by omega : prefixSum a a.size < 2^64),floor_eq];rw [Nat.max_eq_left (by omega : prefixSum a a.size ≤ 1000000000),decide_eq_false (by omega : ¬ 1000000000 ≤ prefixSum a a.size)];rfl)
    rfl rfl (quiet e (physical a.preset 37)) (Event.mk.injEq .. |>.mpr ⟨H37.pc,H37.sp,rfl,rfl⟩)
  obtain ⟨f,walk,post⟩ := rest s38 H38
    ((K38 0 (by decide) (by decide)).trans ((K37 0).trans ((K36 0 (by decide) (by decide)).trans ((K35 0 (by decide) (by decide)).trans R34_0))))
    ((K38 2 (by decide) (by decide)).trans ((K37 2).trans ((K36 2 (by decide) (by decide)).trans ((K35 2 (by decide) (by decide)).trans R34_2))))
    ((K38 3 (by decide) (by decide)).trans ((K37 3).trans ((K36 3 (by decide) (by decide)).trans ((K35 3 (by decide) (by decide)).trans R34_3))))
    ((K38 5 (by decide) (by decide)).trans ((K37 5).trans ((K36 5 (by decide) (by decide)).trans ((K35 5 (by decide) (by decide)).trans R34_5))))
    ((K38 4 (by decide) (by decide)).trans ((K37 4).trans ((K36 4 (by decide) (by decide)).trans ((K35 4 (by decide) (by decide)).trans R34_4))))
    ((K38 6 (by decide) (by decide)).trans ((K37 6).trans ((K36 6 (by decide) (by decide)).trans ((K35 6 (by decide) (by decide)).trans R34_6))))
    R38_7
  exact ⟨f,F35 _ _ (F36 _ _ (F37 _ _ (F38 _ _ (walk)))),post⟩

private theorem useSum (ha : admitted e m a) (_he : Entry m a)
    (h0 : 1000000000 ≤ prefixSum a a.size) (h1 : prefixSum a a.size < 2^64)
    {tail : List Row} (rest : (W e m a) (.p7) tail) :
    (W e m a) (.p6) (useSumPath .arm ++ tail) := by
  intro s34 H34 R34_0 R34_2 R34_3 R34_5 R34_4 R34_6 R34_7
  obtain ⟨s35,F35,H35,R35_9,P35,K35⟩ := regStep ha H34 (movZ 9 51712) (by cases a.preset <;> decide) (by cases a.preset <;> rfl) 9 (by decide) (51712)
    (by exact movZStep _ _ 9 51712)
    rfl rfl (quiet e (physical a.preset 34)) (Event.mk.injEq .. |>.mpr ⟨H34.pc,H34.sp,rfl,rfl⟩)
  obtain ⟨s36,F36,H36,R36_9,P36,K36⟩ := regStep ha H35 (movK 9 15258) (by cases a.preset <;> decide) (by cases a.preset <;> rfl) 9 (by decide) (addr 1000000000)
    (by rw [insertHigh,R35_9];rfl)
    rfl rfl (quiet e (physical a.preset 35)) (Event.mk.injEq .. |>.mpr ⟨H35.pc,H35.sp,rfl,rfl⟩)
  obtain ⟨s37,F37,H37,P37,K37⟩ := cmpReg ha H36 (cmp 7 9) (by cases a.preset <;> decide) (by cases a.preset <;> rfl) ((AddWithCarry64 (get s36 7) (~~~get s36 9) true).2)
    (by exact cmpStep _ _ _ _) rfl rfl (Event.mk.injEq .. |>.mpr ⟨H36.pc,H36.sp,rfl,rfl⟩)
  obtain ⟨s38,F38,H38,R38_7,P38,K38⟩ := regStep ha H37 (.condSelect .W64 .CSEL (r 7) (r 7) (r 9) .CS) (by cases a.preset <;> decide) (by cases a.preset <;> rfl) 7 (by decide) (addr (total a))
    (by rw [chooseMax,P37,condCS,((K37 7).trans ((K36 7 (by decide) (by decide)).trans ((K35 7 (by decide) (by decide)).trans R34_7))),((K37 9).trans R36_9),((K36 7 (by decide) (by decide)).trans ((K35 7 (by decide) (by decide)).trans R34_7)),R36_9,addrVal (by decide : 1000000000 < 2^64),addrVal (by omega : prefixSum a a.size < 2^64),floor_eq];rw [Nat.max_eq_right h0,decide_eq_true h0];rfl)
    rfl rfl (quiet e (physical a.preset 37)) (Event.mk.injEq .. |>.mpr ⟨H37.pc,H37.sp,rfl,rfl⟩)
  obtain ⟨f,walk,post⟩ := rest s38 H38
    ((K38 0 (by decide) (by decide)).trans ((K37 0).trans ((K36 0 (by decide) (by decide)).trans ((K35 0 (by decide) (by decide)).trans R34_0))))
    ((K38 2 (by decide) (by decide)).trans ((K37 2).trans ((K36 2 (by decide) (by decide)).trans ((K35 2 (by decide) (by decide)).trans R34_2))))
    ((K38 3 (by decide) (by decide)).trans ((K37 3).trans ((K36 3 (by decide) (by decide)).trans ((K35 3 (by decide) (by decide)).trans R34_3))))
    ((K38 5 (by decide) (by decide)).trans ((K37 5).trans ((K36 5 (by decide) (by decide)).trans ((K35 5 (by decide) (by decide)).trans R34_5))))
    ((K38 4 (by decide) (by decide)).trans ((K37 4).trans ((K36 4 (by decide) (by decide)).trans ((K35 4 (by decide) (by decide)).trans R34_4))))
    ((K38 6 (by decide) (by decide)).trans ((K37 6).trans ((K36 6 (by decide) (by decide)).trans ((K35 6 (by decide) (by decide)).trans R34_6))))
    R38_7
  exact ⟨f,F35 _ _ (F36 _ _ (F37 _ _ (F38 _ _ (walk)))),post⟩

private theorem saveTotal (ha : admitted e m a) (he : Entry m a)
    (h0 : total a < 2^64)
    {tail : List Row} (rest : (W e m a) (.p8 0) tail) :
    (W e m a) (.p7) (saveTotalPath .arm ++ tail) := by
  intro s38 H38 R38_0 R38_2 R38_3 R38_5 R38_4 R38_6 R38_7
  have frame : Frame m a m := ⟨fun _ _ => rfl⟩
  have A38 : get s38 0 + 256 = addr (a.store+256) := by
    rw [R38_0]
    change addr _ + addr 256 = _
    rw [addrSum]
  obtain ⟨C38,Hwrite38,store38⟩ := H38.store ha (v := total a) (he.grantTotal) (h0)
  let mem38 := s38.mem.write64 (addr (a.store+256)) (addr (total a))
  let s39 := (s38.setMem mem38).advancePC
  have H39 : Ready e mem38.read8 a (physical a.preset 39) s39 := Hwrite38.inc
  have K39 (k : Nat) : get s39 k = get s38 k := rfl
  have F39 : Fragment e s38 s39 (wr e (physical a.preset 38) (a.store+256)) := by
    apply one (i := ⟨physical a.preset 38, by cases a.preset <;> decide⟩) ha.1 H38.loaded H38.running H38.pc
    all_goals rw [show (instrs a.preset)[(⟨physical a.preset 38, by cases a.preset <;> decide⟩ : Fin (words a.preset).size).val]! = save 7 0 256 by cases a.preset <;> rfl]
    · rfl
    · rfl
    · rw [storeAt _ _ 7 0 256 (by rw [A38];exact C38),A38,R38_7]
    · exact Event.mk.injEq .. |>.mpr ⟨H38.pc,H38.sp,congrArg (fun q => [DataAccess.mk true q 8]) A38,rfl⟩
  have frame := frame.put (he.grantTotal) store38
  have data := Filled.start he store38
  obtain ⟨s40,F40,H40,R40_8,P40,K40⟩ := regStep ha H39 (movZ 8 0) (by cases a.preset <;> decide) (by cases a.preset <;> rfl) 8 (by decide) (0)
    (by exact movZStep _ _ 8 0)
    rfl rfl (quiet e (physical a.preset 39)) (Event.mk.injEq .. |>.mpr ⟨H39.pc,H39.sp,rfl,rfl⟩)
  obtain ⟨f,walk,post⟩ := rest mem38.read8 s40 H40 frame data
    ((K40 0 (by decide) (by decide)).trans ((K39 0).trans R38_0))
    ((K40 2 (by decide) (by decide)).trans ((K39 2).trans R38_2))
    ((K40 3 (by decide) (by decide)).trans ((K39 3).trans R38_3))
    ((K40 5 (by decide) (by decide)).trans ((K39 5).trans R38_5))
    ((K40 4 (by decide) (by decide)).trans ((K39 4).trans R38_4))
    ((K40 6 (by decide) (by decide)).trans ((K39 6).trans R38_6))
    R40_8
  exact ⟨f,F39 _ _ (F40 _ _ (walk)),post⟩

private theorem emit (ha : admitted e m a) (he : Entry m a) {i : Nat}
    (h0 : i < a.count)
    {tail : List Row} (rest : (W e m a) (.p9 i) tail) :
    (W e m a) (.p8 i) (emitPath i .arm ++ tail) := by
  intro b s40 H40 frame data R40_0 R40_2 R40_3 R40_5 R40_4 R40_6 R40_8
  obtain ⟨s41,F41,H41,P41,K41⟩ := cmpReg ha H40 (cmp 8 3) (by cases a.preset <;> decide) (by cases a.preset <;> rfl) ((AddWithCarry64 (get s40 8) (~~~get s40 3) true).2)
    (by exact cmpStep _ _ _ _) rfl rfl (Event.mk.injEq .. |>.mpr ⟨H40.pc,H40.sp,rfl,rfl⟩)
  have B41 : ConditionHolds .CS s41.pstate = false := by
    have lim := he.bounds;rw [P41,condCS,R40_8,R40_3,addrVal (by omega),addrVal (by omega)];simp only [decide_eq_true_eq,decide_eq_false_iff_not];omega
  obtain ⟨s42,F42,H42,P42,K42⟩ := takeBranch ha H41 (.bCond .CS 96) (by cases a.preset <;> decide) (by cases a.preset <;> rfl) (physical a.preset 42)
    (by rw [condBranch _ _ .CS 96 false B41];change s41.setPC (s41.pc + 4) = _;rw [H41.pc,pcAt,BitVec.add_assoc,pcAt];cases a.preset <;> rfl) rfl rfl (Event.mk.injEq .. |>.mpr ⟨H41.pc,H41.sp,rfl,rfl⟩)
  obtain ⟨f,walk,post⟩ := rest b s42 H42 frame data
    ((K42 0).trans ((K41 0).trans R40_0))
    ((K42 2).trans ((K41 2).trans R40_2))
    ((K42 3).trans ((K41 3).trans R40_3))
    ((K42 5).trans ((K41 5).trans R40_5))
    ((K42 4).trans ((K41 4).trans R40_4))
    ((K42 6).trans ((K41 6).trans R40_6))
    ((K42 8).trans ((K41 8).trans R40_8))
  exact ⟨f,F41 _ _ (F42 _ _ (walk)),post⟩

private theorem emitted (ha : admitted e m a) (he : Entry m a)
    {tail : List Row} (rest : (W e m a) (.p13) tail) :
    (W e m a) (.p8 a.count) (emittedPath .arm ++ tail) := by
  intro b s40 H40 frame data R40_0 R40_2 R40_3 R40_5 R40_4 R40_6 R40_8
  obtain ⟨s41,F41,H41,P41,K41⟩ := cmpReg ha H40 (cmp 8 3) (by cases a.preset <;> decide) (by cases a.preset <;> rfl) ((AddWithCarry64 (get s40 8) (~~~get s40 3) true).2)
    (by exact cmpStep _ _ _ _) rfl rfl (Event.mk.injEq .. |>.mpr ⟨H40.pc,H40.sp,rfl,rfl⟩)
  have B41 : ConditionHolds .CS s41.pstate = true := by
    have lim := he.bounds;rw [P41,condCS,R40_8,R40_3,addrVal (by omega)];simp only [decide_eq_true_eq,decide_eq_false_iff_not];omega
  obtain ⟨s42,F42,H42,P42,K42⟩ := takeBranch ha H41 (.bCond .CS 96) (by cases a.preset <;> decide) (by cases a.preset <;> rfl) (physical a.preset 65)
    (by rw [condBranch _ _ .CS 96 true B41];change s41.setPC (s41.pc + 96) = _;rw [H41.pc,pcAt,BitVec.add_assoc,pcAt];cases a.preset <;> rfl) rfl rfl (Event.mk.injEq .. |>.mpr ⟨H41.pc,H41.sp,rfl,rfl⟩)
  obtain ⟨f,walk,post⟩ := rest b s42 H42 frame data
    ((K42 0).trans ((K41 0).trans R40_0))
  exact ⟨f,F41 _ _ (F42 _ _ (walk)),post⟩

private theorem outside (ha : admitted e m a) (he : Entry m a) {i : Nat}
    (h0 : i < a.count) (h1 : a.size ≤ i)
    {tail : List Row} (rest : (W e m a) (.p12 i) tail) :
    (W e m a) (.p9 i) (outsidePath i .arm ++ tail) := by
  intro b s42 H42 frame data R42_0 R42_2 R42_3 R42_5 R42_4 R42_6 R42_8
  have value := data.pending i (Nat.le_refl _) h0
  have A42 : get s42 2 + 24 = addr (row a i+24) := by rw [R42_2];change addr _ + addr 24 = _;rw [addrSum]
  obtain ⟨C42,V42⟩ := H42.load (he.grantFlags h0) (value)
  obtain ⟨s43,F43,H43,R43_12,P43,K43⟩ := regStep ha H42 (loadOff 12 2 24) (by cases a.preset <;> decide) (by cases a.preset <;> rfl) 12 (by decide) (addr ((a.flags i).toNat))
    (by rw [loadField _ _ 12 2 24 (by rw [A42];exact C42),A42,V42])
    rfl rfl (rd e (physical a.preset 42) (row a i+24)) (Event.mk.injEq .. |>.mpr ⟨H42.pc,H42.sp,congrArg (fun q => [DataAccess.mk false q 8]) A42,rfl⟩)
  obtain ⟨s44,F44,H44,R44_11,P44,K44⟩ := regStep ha H43 (movZ 11 26) (by cases a.preset <;> decide) (by cases a.preset <;> rfl) 11 (by decide) (26)
    (by exact movZStep _ _ 11 26)
    rfl rfl (quiet e (physical a.preset 43)) (Event.mk.injEq .. |>.mpr ⟨H43.pc,H43.sp,rfl,rfl⟩)
  obtain ⟨s45,F45,H45,R45_12,P45,K45⟩ := regStep ha H44 (.logicalShift .W64 .AND (r 12) (r 12) (r 11) .LSL 0) (by cases a.preset <;> decide) (by cases a.preset <;> rfl) 12 (by decide) (addr (keep a i))
    (by rw [maskStep,((K44 12 (by decide) (by decide)).trans R43_12),R44_11];change (put s44 12 (addr (a.flags i).toNat &&& 26)).advancePC = _;rw [maskFlags])
    rfl rfl (quiet e (physical a.preset 44)) (Event.mk.injEq .. |>.mpr ⟨H44.pc,H44.sp,rfl,rfl⟩)
  obtain ⟨s46,F46,H46,R46_11,P46,K46⟩ := regStep ha H45 (movZ 11 0) (by cases a.preset <;> decide) (by cases a.preset <;> rfl) 11 (by decide) (0)
    (by exact movZStep _ _ 11 0)
    rfl rfl (quiet e (physical a.preset 45)) (Event.mk.injEq .. |>.mpr ⟨H45.pc,H45.sp,rfl,rfl⟩)
  obtain ⟨s47,F47,H47,P47,K47⟩ := cmpReg ha H46 (cmp 8 5) (by cases a.preset <;> decide) (by cases a.preset <;> rfl) ((AddWithCarry64 (get s46 8) (~~~get s46 5) true).2)
    (by exact cmpStep _ _ _ _) rfl rfl (Event.mk.injEq .. |>.mpr ⟨H46.pc,H46.sp,rfl,rfl⟩)
  have B47 : ConditionHolds .CS s47.pstate = true := by
    have lim := he.bounds;rw [P47,condCS,((K46 8 (by decide) (by decide)).trans ((K45 8 (by decide) (by decide)).trans ((K44 8 (by decide) (by decide)).trans ((K43 8 (by decide) (by decide)).trans R42_8)))),((K46 5 (by decide) (by decide)).trans ((K45 5 (by decide) (by decide)).trans ((K44 5 (by decide) (by decide)).trans ((K43 5 (by decide) (by decide)).trans R42_5)))),addrVal (by omega),addrVal (by omega)];simp only [decide_eq_true_eq,decide_eq_false_iff_not];omega
  obtain ⟨s48,F48,H48,P48,K48⟩ := takeBranch ha H47 (.bCond .CS 52) (by cases a.preset <;> decide) (by cases a.preset <;> rfl) (physical a.preset 60)
    (by rw [condBranch _ _ .CS 52 true B47];change s47.setPC (s47.pc + 52) = _;rw [H47.pc,pcAt,BitVec.add_assoc,pcAt];cases a.preset <;> rfl) rfl rfl (Event.mk.injEq .. |>.mpr ⟨H47.pc,H47.sp,rfl,rfl⟩)
  obtain ⟨f,walk,post⟩ := rest b s48 H48 frame data
    ((K48 0).trans ((K47 0).trans ((K46 0 (by decide) (by decide)).trans ((K45 0 (by decide) (by decide)).trans ((K44 0 (by decide) (by decide)).trans ((K43 0 (by decide) (by decide)).trans R42_0))))))
    ((K48 2).trans ((K47 2).trans ((K46 2 (by decide) (by decide)).trans ((K45 2 (by decide) (by decide)).trans ((K44 2 (by decide) (by decide)).trans ((K43 2 (by decide) (by decide)).trans R42_2))))))
    ((K48 3).trans ((K47 3).trans ((K46 3 (by decide) (by decide)).trans ((K45 3 (by decide) (by decide)).trans ((K44 3 (by decide) (by decide)).trans ((K43 3 (by decide) (by decide)).trans R42_3))))))
    ((K48 5).trans ((K47 5).trans ((K46 5 (by decide) (by decide)).trans ((K45 5 (by decide) (by decide)).trans ((K44 5 (by decide) (by decide)).trans ((K43 5 (by decide) (by decide)).trans R42_5))))))
    (by rw [Nat.min_eq_right (by omega : a.size ≤ i+1)];simpa only [Nat.min_eq_right h1] using ((K48 4).trans ((K47 4).trans ((K46 4 (by decide) (by decide)).trans ((K45 4 (by decide) (by decide)).trans ((K44 4 (by decide) (by decide)).trans ((K43 4 (by decide) (by decide)).trans R42_4)))))))
    ((K48 6).trans ((K47 6).trans ((K46 6 (by decide) (by decide)).trans ((K45 6 (by decide) (by decide)).trans ((K44 6 (by decide) (by decide)).trans ((K43 6 (by decide) (by decide)).trans R42_6))))))
    ((K48 8).trans ((K47 8).trans ((K46 8 (by decide) (by decide)).trans ((K45 8 (by decide) (by decide)).trans ((K44 8 (by decide) (by decide)).trans ((K43 8 (by decide) (by decide)).trans R42_8))))))
    (by simp only [newBalance,newFlags,Nat.not_lt.mpr h1,ite_false];exact ((K48 12).trans ((K47 12).trans ((K46 12 (by decide) (by decide)).trans R45_12))))
    (by simp only [newBalance,newFlags,Nat.not_lt.mpr h1,ite_false];exact ((K48 11).trans ((K47 11).trans R46_11)))
  exact ⟨f,F43 _ _ (F44 _ _ (F45 _ _ (F46 _ _ (F47 _ _ (F48 _ _ (walk)))))),post⟩

private theorem inside (ha : admitted e m a) (he : Entry m a) {i : Nat}
    (h0 : i < a.count) (h1 : i < a.size)
    {tail : List Row} (rest : (W e m a) (.p10 i) tail) :
    (W e m a) (.p9 i) (insidePath i .arm ++ tail) := by
  intro b s42 H42 frame data R42_0 R42_2 R42_3 R42_5 R42_4 R42_6 R42_8
  have value := data.pending i (Nat.le_refl _) h0
  have A42 : get s42 2 + 24 = addr (row a i+24) := by rw [R42_2];change addr _ + addr 24 = _;rw [addrSum]
  obtain ⟨C42,V42⟩ := H42.load (he.grantFlags h0) (value)
  obtain ⟨s43,F43,H43,R43_12,P43,K43⟩ := regStep ha H42 (loadOff 12 2 24) (by cases a.preset <;> decide) (by cases a.preset <;> rfl) 12 (by decide) (addr ((a.flags i).toNat))
    (by rw [loadField _ _ 12 2 24 (by rw [A42];exact C42),A42,V42])
    rfl rfl (rd e (physical a.preset 42) (row a i+24)) (Event.mk.injEq .. |>.mpr ⟨H42.pc,H42.sp,congrArg (fun q => [DataAccess.mk false q 8]) A42,rfl⟩)
  obtain ⟨s44,F44,H44,R44_11,P44,K44⟩ := regStep ha H43 (movZ 11 26) (by cases a.preset <;> decide) (by cases a.preset <;> rfl) 11 (by decide) (26)
    (by exact movZStep _ _ 11 26)
    rfl rfl (quiet e (physical a.preset 43)) (Event.mk.injEq .. |>.mpr ⟨H43.pc,H43.sp,rfl,rfl⟩)
  obtain ⟨s45,F45,H45,R45_12,P45,K45⟩ := regStep ha H44 (.logicalShift .W64 .AND (r 12) (r 12) (r 11) .LSL 0) (by cases a.preset <;> decide) (by cases a.preset <;> rfl) 12 (by decide) (addr (keep a i))
    (by rw [maskStep,((K44 12 (by decide) (by decide)).trans R43_12),R44_11];change (put s44 12 (addr (a.flags i).toNat &&& 26)).advancePC = _;rw [maskFlags])
    rfl rfl (quiet e (physical a.preset 44)) (Event.mk.injEq .. |>.mpr ⟨H44.pc,H44.sp,rfl,rfl⟩)
  obtain ⟨s46,F46,H46,R46_11,P46,K46⟩ := regStep ha H45 (movZ 11 0) (by cases a.preset <;> decide) (by cases a.preset <;> rfl) 11 (by decide) (0)
    (by exact movZStep _ _ 11 0)
    rfl rfl (quiet e (physical a.preset 45)) (Event.mk.injEq .. |>.mpr ⟨H45.pc,H45.sp,rfl,rfl⟩)
  obtain ⟨s47,F47,H47,P47,K47⟩ := cmpReg ha H46 (cmp 8 5) (by cases a.preset <;> decide) (by cases a.preset <;> rfl) ((AddWithCarry64 (get s46 8) (~~~get s46 5) true).2)
    (by exact cmpStep _ _ _ _) rfl rfl (Event.mk.injEq .. |>.mpr ⟨H46.pc,H46.sp,rfl,rfl⟩)
  have B47 : ConditionHolds .CS s47.pstate = false := by
    have lim := he.bounds;rw [P47,condCS,((K46 8 (by decide) (by decide)).trans ((K45 8 (by decide) (by decide)).trans ((K44 8 (by decide) (by decide)).trans ((K43 8 (by decide) (by decide)).trans R42_8)))),((K46 5 (by decide) (by decide)).trans ((K45 5 (by decide) (by decide)).trans ((K44 5 (by decide) (by decide)).trans ((K43 5 (by decide) (by decide)).trans R42_5)))),addrVal (by omega),addrVal (by omega)];simp only [decide_eq_true_eq,decide_eq_false_iff_not];omega
  obtain ⟨s48,F48,H48,P48,K48⟩ := takeBranch ha H47 (.bCond .CS 52) (by cases a.preset <;> decide) (by cases a.preset <;> rfl) (physical a.preset 48)
    (by rw [condBranch _ _ .CS 52 false B47];change s47.setPC (s47.pc + 4) = _;rw [H47.pc,pcAt,BitVec.add_assoc,pcAt];cases a.preset <;> rfl) rfl rfl (Event.mk.injEq .. |>.mpr ⟨H47.pc,H47.sp,rfl,rfl⟩)
  obtain ⟨f,walk,post⟩ := rest b s48 H48 frame data
    ((K48 0).trans ((K47 0).trans ((K46 0 (by decide) (by decide)).trans ((K45 0 (by decide) (by decide)).trans ((K44 0 (by decide) (by decide)).trans ((K43 0 (by decide) (by decide)).trans R42_0))))))
    ((K48 2).trans ((K47 2).trans ((K46 2 (by decide) (by decide)).trans ((K45 2 (by decide) (by decide)).trans ((K44 2 (by decide) (by decide)).trans ((K43 2 (by decide) (by decide)).trans R42_2))))))
    ((K48 3).trans ((K47 3).trans ((K46 3 (by decide) (by decide)).trans ((K45 3 (by decide) (by decide)).trans ((K44 3 (by decide) (by decide)).trans ((K43 3 (by decide) (by decide)).trans R42_3))))))
    ((K48 5).trans ((K47 5).trans ((K46 5 (by decide) (by decide)).trans ((K45 5 (by decide) (by decide)).trans ((K44 5 (by decide) (by decide)).trans ((K43 5 (by decide) (by decide)).trans R42_5))))))
    (by rw [← Nat.min_eq_left (Nat.le_of_lt h1)];exact ((K48 4).trans ((K47 4).trans ((K46 4 (by decide) (by decide)).trans ((K45 4 (by decide) (by decide)).trans ((K44 4 (by decide) (by decide)).trans ((K43 4 (by decide) (by decide)).trans R42_4)))))))
    ((K48 6).trans ((K47 6).trans ((K46 6 (by decide) (by decide)).trans ((K45 6 (by decide) (by decide)).trans ((K44 6 (by decide) (by decide)).trans ((K43 6 (by decide) (by decide)).trans R42_6))))))
    ((K48 8).trans ((K47 8).trans ((K46 8 (by decide) (by decide)).trans ((K45 8 (by decide) (by decide)).trans ((K44 8 (by decide) (by decide)).trans ((K43 8 (by decide) (by decide)).trans R42_8))))))
    ((K48 12).trans ((K47 12).trans ((K46 12 (by decide) (by decide)).trans R45_12)))
  exact ⟨f,F43 _ _ (F44 _ _ (F45 _ _ (F46 _ _ (F47 _ _ (F48 _ _ (walk)))))),post⟩

private theorem prepare (ha : admitted e m a) (he : Entry m a) {i : Nat}
    (h0 : i < a.size)
    {tail : List Row} (rest : (W e m a) (.p12 i) tail) :
    (W e m a) (.p11 i) (preparePath i .arm ++ tail) := by
  intro b s56 H56 frame data R56_0 R56_2 R56_3 R56_5 R56_4 R56_6 R56_10 R56_8 R56_12
  obtain ⟨s57,F57,H57,R57_12,P57,K57⟩ := regStep ha H56 (.logicalImm .W64 .ORR (r 12) (r 12) 4) (by cases a.preset <;> decide) (by cases a.preset <;> rfl) 12 (by decide) (addr ((keep a i ||| 4)))
    (by rw [addTag,R56_12];change (put s56 12 (addr (keep a i) ||| addr 4)).advancePC = _;rw [orFlags])
    rfl rfl (quiet e (physical a.preset 56)) (Event.mk.injEq .. |>.mpr ⟨H56.pc,H56.sp,rfl,rfl⟩)
  obtain ⟨s58,F58,H58,R58_12,P58,K58⟩ := regStep ha H57 (.logicalShift .W64 .ORR (r 12) (r 12) (r 10) .LSL 0) (by cases a.preset <;> decide) (by cases a.preset <;> rfl) 12 (by decide) (addr ((keep a i ||| 4) ||| mark a i))
    (by rw [addBit,R57_12,((K57 10 (by decide) (by decide)).trans R56_10),orFlags])
    rfl rfl (quiet e (physical a.preset 57)) (Event.mk.injEq .. |>.mpr ⟨H57.pc,H57.sp,rfl,rfl⟩)
  have A58 : get s58 4 + 80 = addr (record a i+80) := by rw [((K58 4 (by decide) (by decide)).trans ((K57 4 (by decide) (by decide)).trans R56_4))];change addr _ + addr 80 = _;rw [addrSum]
  obtain ⟨C58,V58⟩ := H58.load (he.grantBalance h0) ((frame.validator he h0 (p := 80) (by decide)).trans (he.balance i h0))
  obtain ⟨s59,F59,H59,R59_11,P59,K59⟩ := regStep ha H58 (loadOff 11 4 80) (by cases a.preset <;> decide) (by cases a.preset <;> rfl) 11 (by decide) (addr (bal a i))
    (by rw [loadField _ _ 11 4 80 (by rw [A58];exact C58),A58,V58])
    rfl rfl (rd e (physical a.preset 58) (record a i+80)) (Event.mk.injEq .. |>.mpr ⟨H58.pc,H58.sp,congrArg (fun q => [DataAccess.mk false q 8]) A58,rfl⟩)
  obtain ⟨s60,F60,H60,R60_4,P60,K60⟩ := regStep ha H59 (immOp .ADD 4 4 128) (by cases a.preset <;> decide) (by cases a.preset <;> rfl) 4 (by decide) (addr (record a (min (i+1) a.size)))
    (by rw [incStep,((K59 4 (by decide) (by decide)).trans ((K58 4 (by decide) (by decide)).trans ((K57 4 (by decide) (by decide)).trans R56_4)))];change (put s59 4 (addr _ + addr 128)).advancePC = _;rw [addrSum];rw [Nat.min_eq_left h0];simp only [row,record,Nat.mul_succ,Nat.add_assoc])
    rfl rfl (quiet e (physical a.preset 59)) (Event.mk.injEq .. |>.mpr ⟨H59.pc,H59.sp,rfl,rfl⟩)
  obtain ⟨f,walk,post⟩ := rest b s60 H60 frame data
    ((K60 0 (by decide) (by decide)).trans ((K59 0 (by decide) (by decide)).trans ((K58 0 (by decide) (by decide)).trans ((K57 0 (by decide) (by decide)).trans R56_0))))
    ((K60 2 (by decide) (by decide)).trans ((K59 2 (by decide) (by decide)).trans ((K58 2 (by decide) (by decide)).trans ((K57 2 (by decide) (by decide)).trans R56_2))))
    ((K60 3 (by decide) (by decide)).trans ((K59 3 (by decide) (by decide)).trans ((K58 3 (by decide) (by decide)).trans ((K57 3 (by decide) (by decide)).trans R56_3))))
    ((K60 5 (by decide) (by decide)).trans ((K59 5 (by decide) (by decide)).trans ((K58 5 (by decide) (by decide)).trans ((K57 5 (by decide) (by decide)).trans R56_5))))
    R60_4
    ((K60 6 (by decide) (by decide)).trans ((K59 6 (by decide) (by decide)).trans ((K58 6 (by decide) (by decide)).trans ((K57 6 (by decide) (by decide)).trans R56_6))))
    ((K60 8 (by decide) (by decide)).trans ((K59 8 (by decide) (by decide)).trans ((K58 8 (by decide) (by decide)).trans ((K57 8 (by decide) (by decide)).trans R56_8))))
    (by simp only [newBalance,newFlags,h0,ite_true];exact ((K60 12 (by decide) (by decide)).trans ((K59 12 (by decide) (by decide)).trans R58_12)))
    (by simp only [newBalance,newFlags,h0,ite_true];exact ((K60 11 (by decide) (by decide)).trans R59_11))
  exact ⟨f,F57 _ _ (F58 _ _ (F59 _ _ (F60 _ _ (walk)))),post⟩

private theorem saveRow (ha : admitted e m a) (he : Entry m a) {i : Nat}
    (h0 : i < a.count)
    {tail : List Row} (rest : (W e m a) (.p8 (i+1)) tail) :
    (W e m a) (.p12 i) (saveRowPath i .arm ++ tail) := by
  intro b s60 H60 frame data R60_0 R60_2 R60_3 R60_5 R60_4 R60_6 R60_8 R60_12 R60_11
  have A60 : get s60 2 + 16 = addr (row a i+16) := by
    rw [R60_2]
    change addr _ + addr 16 = _
    rw [addrSum]
  obtain ⟨C60,Hwrite60,store60⟩ := H60.store ha (v := newBalance a i) (he.grantSavebal h0) (balance_lt a i)
  let mem60 := s60.mem.write64 (addr (row a i+16)) (addr (newBalance a i))
  let s61 := (s60.setMem mem60).advancePC
  have H61 : Ready e mem60.read8 a (physical a.preset 61) s61 := Hwrite60.inc
  have K61 (k : Nat) : get s61 k = get s60 k := rfl
  have F61 : Fragment e s60 s61 (wr e (physical a.preset 60) (row a i+16)) := by
    apply one (i := ⟨physical a.preset 60, by cases a.preset <;> decide⟩) ha.1 H60.loaded H60.running H60.pc
    all_goals rw [show (instrs a.preset)[(⟨physical a.preset 60, by cases a.preset <;> decide⟩ : Fin (words a.preset).size).val]! = save 11 2 16 by cases a.preset <;> rfl]
    · rfl
    · rfl
    · rw [storeAt _ _ 11 2 16 (by rw [A60];exact C60),A60,R60_11]
    · exact Event.mk.injEq .. |>.mpr ⟨H60.pc,H60.sp,congrArg (fun q => [DataAccess.mk true q 8]) A60,rfl⟩
  have frame := frame.put (he.grantSavebal h0) store60
  have A61 : get s61 2 + 24 = addr (row a i+24) := by
    rw [((K61 2).trans R60_2)]
    change addr _ + addr 24 = _
    rw [addrSum]
  obtain ⟨C61,Hwrite61,store61⟩ := H61.store ha (v := newFlags a i) (he.grantSaveflags h0) (flags_lt a i)
  let mem61 := s61.mem.write64 (addr (row a i+24)) (addr (newFlags a i))
  let s62 := (s61.setMem mem61).advancePC
  have H62 : Ready e mem61.read8 a (physical a.preset 62) s62 := Hwrite61.inc
  have K62 (k : Nat) : get s62 k = get s61 k := rfl
  have F62 : Fragment e s61 s62 (wr e (physical a.preset 61) (row a i+24)) := by
    apply one (i := ⟨physical a.preset 61, by cases a.preset <;> decide⟩) ha.1 H61.loaded H61.running H61.pc
    all_goals rw [show (instrs a.preset)[(⟨physical a.preset 61, by cases a.preset <;> decide⟩ : Fin (words a.preset).size).val]! = save 12 2 24 by cases a.preset <;> rfl]
    · rfl
    · rfl
    · rw [storeAt _ _ 12 2 24 (by rw [A61];exact C61),A61,((K61 12).trans R60_12)]
    · exact Event.mk.injEq .. |>.mpr ⟨H61.pc,H61.sp,congrArg (fun q => [DataAccess.mk true q 8]) A61,rfl⟩
  have frame := frame.put (he.grantSaveflags h0) store61
  have data := data.push he h0 store60 store61
  obtain ⟨s63,F63,H63,R63_2,P63,K63⟩ := regStep ha H62 (immOp .ADD 2 2 32) (by cases a.preset <;> decide) (by cases a.preset <;> rfl) 2 (by decide) (addr (row a (i+1)))
    (by rw [incStep,((K62 2).trans ((K61 2).trans R60_2))];change (put s62 2 (addr _ + addr 32)).advancePC = _;rw [addrSum];simp only [row,record,Nat.mul_succ,Nat.add_assoc])
    rfl rfl (quiet e (physical a.preset 62)) (Event.mk.injEq .. |>.mpr ⟨H62.pc,H62.sp,rfl,rfl⟩)
  obtain ⟨s64,F64,H64,R64_8,P64,K64⟩ := regStep ha H63 (immOp .ADD 8 8 1) (by cases a.preset <;> decide) (by cases a.preset <;> rfl) 8 (by decide) (addr (i+1))
    (by rw [incStep,((K63 8 (by decide) (by decide)).trans ((K62 8).trans ((K61 8).trans R60_8)))];change (put s63 8 (addr _ + addr 1)).advancePC = _;rw [addrSum])
    rfl rfl (quiet e (physical a.preset 63)) (Event.mk.injEq .. |>.mpr ⟨H63.pc,H63.sp,rfl,rfl⟩)
  obtain ⟨s65,F65,H65,P65,K65⟩ := takeBranch ha H64 (.b (-96)) (by cases a.preset <;> decide) (by cases a.preset <;> rfl) (physical a.preset 40)
    (by change s64.setPC (s64.pc + (-96)) = _;rw [H64.pc,pcAt,BitVec.add_assoc,pcAt];cases a.preset <;> rfl) rfl rfl (Event.mk.injEq .. |>.mpr ⟨H64.pc,H64.sp,rfl,rfl⟩)
  obtain ⟨f,walk,post⟩ := rest mem61.read8 s65 H65 frame data
    ((K65 0).trans ((K64 0 (by decide) (by decide)).trans ((K63 0 (by decide) (by decide)).trans ((K62 0).trans ((K61 0).trans R60_0)))))
    ((K65 2).trans ((K64 2 (by decide) (by decide)).trans R63_2))
    ((K65 3).trans ((K64 3 (by decide) (by decide)).trans ((K63 3 (by decide) (by decide)).trans ((K62 3).trans ((K61 3).trans R60_3)))))
    ((K65 5).trans ((K64 5 (by decide) (by decide)).trans ((K63 5 (by decide) (by decide)).trans ((K62 5).trans ((K61 5).trans R60_5)))))
    ((K65 4).trans ((K64 4 (by decide) (by decide)).trans ((K63 4 (by decide) (by decide)).trans ((K62 4).trans ((K61 4).trans R60_4)))))
    ((K65 6).trans ((K64 6 (by decide) (by decide)).trans ((K63 6 (by decide) (by decide)).trans ((K62 6).trans ((K61 6).trans R60_6)))))
    ((K65 8).trans R64_8)
  exact ⟨f,F61 _ _ (F62 _ _ (F63 _ _ (F64 _ _ (F65 _ _ (walk))))),post⟩

private theorem copyCheckpoint (ha : admitted e m a) (he : Entry m a)
    {tail : List Row} (rest : (W e m a) (.p14) tail) :
    (W e m a) (.p13) (copyCheckpointPath .arm ++ tail) := by
  intro b s65 H65 frame data R65_0
  have copy0 : Copied a 0 b := ⟨data,by intro k hk;omega⟩
  obtain ⟨s66,F66,H66,R66_9,P66,K66⟩ := regStep ha H65 (immOp .ADD 9 0 216) (by cases a.preset <;> decide) (by cases a.preset <;> rfl) 9 (by decide) (addr (a.store+216))
    (by rw [incStep,R65_0];change (put s65 9 (addr _ + addr 216)).advancePC = _;rw [addrSum])
    rfl rfl (quiet e (physical a.preset 65)) (Event.mk.injEq .. |>.mpr ⟨H65.pc,H65.sp,rfl,rfl⟩)
  obtain ⟨s67,F67,H67,R67_10,P67,K67⟩ := regStep ha H66 (immOp .ADD 10 0 24) (by cases a.preset <;> decide) (by cases a.preset <;> rfl) 10 (by decide) (addr (a.store+24))
    (by rw [incStep,((K66 0 (by decide) (by decide)).trans R65_0)];change (put s66 10 (addr _ + addr 24)).advancePC = _;rw [addrSum])
    rfl rfl (quiet e (physical a.preset 66)) (Event.mk.injEq .. |>.mpr ⟨H66.pc,H66.sp,rfl,rfl⟩)
  have A67 : get s67 10 + 0#64 = addr (a.store+24+8*0) := by
    rw [R67_10]
    change addr _ + addr 0 = _
    rw [addrSum]
  have N67 : addr (a.store+24+8*0) + 8#64 = addr (a.store+24+8*1) := by
    change addr _ + addr 8 = _
    rw [addrSum,Nat.add_assoc]
    <;> rfl
  obtain ⟨C67_0,V67_0⟩ := H67.load (he.grantSrc (by decide : 0 < 5)) (frame.source he (by decide : 0 < 5))
  obtain ⟨C67_1,V67_1⟩ := H67.load (he.grantSrc (by decide : 1 < 5)) (frame.source he (by decide : 1 < 5))
  let s68 := (put (put s67 16 (addr (a.checkpoint 0).toNat)) 17 (addr (a.checkpoint 1).toNat)).advancePC
  have H68 : Ready e b a (physical a.preset 68) s68 :=
    ((H67.assign 16 (by decide) _).assign 17 (by decide) _).inc
  have R68_16 : get s68 16 = addr (a.checkpoint 0).toNat := by
    unfold s68
    rw [getNext,getPutOther _ _ _ _ (by decide),getPutSame _ _ _ (by decide)]
  have R68_17 : get s68 17 = addr (a.checkpoint 1).toNat := by
    unfold s68
    rw [getNext,getPutSame _ _ _ (by decide)]
  have K68 (k : Nat) (lo : k < 16) : get s68 k = get s67 k := by
    unfold s68
    rw [getNext,getPutOther,getPutOther]
    all_goals intro eq;have := congrArg BitVec.toNat eq;simp only [BitVec.toNat_ofNat] at this;omega
  have F68 : Fragment e s67 s68 (observe e a (67,.pairIn 0)) := by
    apply one (i := ⟨physical a.preset 67, by cases a.preset <;> decide⟩) ha.1 H67.loaded H67.running H67.pc
    all_goals rw [show (instrs a.preset)[(⟨physical a.preset 67, by cases a.preset <;> decide⟩ : Fin (words a.preset).size).val]! = .ldp .W64 false (r 16) (r 17) (.Offset (r 10) 0) by cases a.preset <;> rfl]
    · rfl
    · rfl
    · change e.prog.evalInst (.ldp .W64 false (.gpr 16#5) (.gpr 17#5) (.Offset (.gpr 10#5) 0#64)) s67 = _
      rw [step_ldp _ _ _ _ _ _ _ _ (by decide) (by decide) A67 N67 C67_0 C67_1,V67_0,V67_1]
      <;> rfl
    · exact Event.mk.injEq .. |>.mpr ⟨H67.pc,H67.sp,
        congrArg (fun q => [DataAccess.mk false q 8,DataAccess.mk false (q+8) 8]) A67,rfl⟩
  have A68 : get s68 9 + 0#64 = addr (a.store+216+8*0) := by
    rw [((K68 9 (by decide)).trans ((K67 9 (by decide) (by decide)).trans R66_9))]
    change addr _ + addr 0 = _
    rw [addrSum]
  have N68 : addr (a.store+216+8*0) + 8#64 = addr (a.store+216+8*1) := by
    change addr _ + addr 8 = _
    rw [addrSum,Nat.add_assoc]
    <;> rfl
  obtain ⟨C68_0,U68,w68⟩ := H68.store ha (v := (a.checkpoint 0).toNat)
    (he.grantDst (by decide : 0 < 5)) (UInt64.toNat_lt _)
  have C68_1 := (H68.store ha (v := (a.checkpoint 1).toNat)
    (he.grantDst (by decide : 1 < 5)) (UInt64.toNat_lt _)).1
  obtain ⟨_,T68,x68⟩ := U68.store ha (v := (a.checkpoint 1).toNat)
    (he.grantDst (by decide : 1 < 5)) (UInt64.toNat_lt _)
  let buf68 := (s68.mem.write64 (addr (a.store+216+8*0)) (addr (a.checkpoint 0).toNat)).write64
    (addr (a.store+216+8*1)) (addr (a.checkpoint 1).toNat)
  let s69 := (s68.setMem buf68).advancePC
  have H69 : Ready e buf68.read8 a (physical a.preset 69) s69 := T68.inc
  have K69 (k : Nat) : get s69 k = get s68 k := rfl
  have frame := (frame.put (he.grantDst (by decide : 0 < 5)) w68).put
    (he.grantDst (by decide : 1 < 5)) x68
  have copy2 : Copied a 2 buf68.read8 :=
    (copy0.next he (by decide) w68).next he (by decide) x68
  have F69 : Fragment e s68 s69 (observe e a (68,.pairOut 0)) := by
    apply one (i := ⟨physical a.preset 68, by cases a.preset <;> decide⟩) ha.1 H68.loaded H68.running H68.pc
    all_goals rw [show (instrs a.preset)[(⟨physical a.preset 68, by cases a.preset <;> decide⟩ : Fin (words a.preset).size).val]! = .stp .W64 (r 16) (r 17) (.Offset (r 9) 0) by cases a.preset <;> rfl]
    · rfl
    · rfl
    · change e.prog.evalInst (.stp .W64 (.gpr 16#5) (.gpr 17#5) (.Offset (.gpr 9#5) 0#64)) s68 = _
      change s68.readReg64 (.gpr 16#5) = _ at R68_16
      change s68.readReg64 (.gpr 17#5) = _ at R68_17
      rw [step_stp _ _ _ _ _ _ _ _ A68 N68 C68_0 C68_1,R68_16,R68_17]
      <;> rfl
    · exact Event.mk.injEq .. |>.mpr ⟨H68.pc,H68.sp,
        congrArg (fun q => [DataAccess.mk true q 8,DataAccess.mk true (q+8) 8]) A68,rfl⟩
  have A69 : get s69 10 + 16#64 = addr (a.store+24+8*2) := by
    rw [((K69 10).trans ((K68 10 (by decide)).trans R67_10))]
    change addr _ + addr 16 = _
    rw [addrSum]
  have N69 : addr (a.store+24+8*2) + 8#64 = addr (a.store+24+8*3) := by
    change addr _ + addr 8 = _
    rw [addrSum,Nat.add_assoc]
    <;> rfl
  obtain ⟨C69_0,V69_0⟩ := H69.load (he.grantSrc (by decide : 2 < 5)) (frame.source he (by decide : 2 < 5))
  obtain ⟨C69_1,V69_1⟩ := H69.load (he.grantSrc (by decide : 3 < 5)) (frame.source he (by decide : 3 < 5))
  let s70 := (put (put s69 16 (addr (a.checkpoint 2).toNat)) 17 (addr (a.checkpoint 3).toNat)).advancePC
  have H70 : Ready e buf68.read8 a (physical a.preset 70) s70 :=
    ((H69.assign 16 (by decide) _).assign 17 (by decide) _).inc
  have R70_16 : get s70 16 = addr (a.checkpoint 2).toNat := by
    unfold s70
    rw [getNext,getPutOther _ _ _ _ (by decide),getPutSame _ _ _ (by decide)]
  have R70_17 : get s70 17 = addr (a.checkpoint 3).toNat := by
    unfold s70
    rw [getNext,getPutSame _ _ _ (by decide)]
  have K70 (k : Nat) (lo : k < 16) : get s70 k = get s69 k := by
    unfold s70
    rw [getNext,getPutOther,getPutOther]
    all_goals intro eq;have := congrArg BitVec.toNat eq;simp only [BitVec.toNat_ofNat] at this;omega
  have F70 : Fragment e s69 s70 (observe e a (69,.pairIn 2)) := by
    apply one (i := ⟨physical a.preset 69, by cases a.preset <;> decide⟩) ha.1 H69.loaded H69.running H69.pc
    all_goals rw [show (instrs a.preset)[(⟨physical a.preset 69, by cases a.preset <;> decide⟩ : Fin (words a.preset).size).val]! = .ldp .W64 false (r 16) (r 17) (.Offset (r 10) 16) by cases a.preset <;> rfl]
    · rfl
    · rfl
    · change e.prog.evalInst (.ldp .W64 false (.gpr 16#5) (.gpr 17#5) (.Offset (.gpr 10#5) 16#64)) s69 = _
      rw [step_ldp _ _ _ _ _ _ _ _ (by decide) (by decide) A69 N69 C69_0 C69_1,V69_0,V69_1]
      <;> rfl
    · exact Event.mk.injEq .. |>.mpr ⟨H69.pc,H69.sp,
        congrArg (fun q => [DataAccess.mk false q 8,DataAccess.mk false (q+8) 8]) A69,rfl⟩
  have A70 : get s70 9 + 16#64 = addr (a.store+216+8*2) := by
    rw [((K70 9 (by decide)).trans ((K69 9).trans ((K68 9 (by decide)).trans ((K67 9 (by decide) (by decide)).trans R66_9))))]
    change addr _ + addr 16 = _
    rw [addrSum]
  have N70 : addr (a.store+216+8*2) + 8#64 = addr (a.store+216+8*3) := by
    change addr _ + addr 8 = _
    rw [addrSum,Nat.add_assoc]
    <;> rfl
  obtain ⟨C70_0,U70,w70⟩ := H70.store ha (v := (a.checkpoint 2).toNat)
    (he.grantDst (by decide : 2 < 5)) (UInt64.toNat_lt _)
  have C70_1 := (H70.store ha (v := (a.checkpoint 3).toNat)
    (he.grantDst (by decide : 3 < 5)) (UInt64.toNat_lt _)).1
  obtain ⟨_,T70,x70⟩ := U70.store ha (v := (a.checkpoint 3).toNat)
    (he.grantDst (by decide : 3 < 5)) (UInt64.toNat_lt _)
  let buf70 := (s70.mem.write64 (addr (a.store+216+8*2)) (addr (a.checkpoint 2).toNat)).write64
    (addr (a.store+216+8*3)) (addr (a.checkpoint 3).toNat)
  let s71 := (s70.setMem buf70).advancePC
  have H71 : Ready e buf70.read8 a (physical a.preset 71) s71 := T70.inc
  have K71 (k : Nat) : get s71 k = get s70 k := rfl
  have frame := (frame.put (he.grantDst (by decide : 2 < 5)) w70).put
    (he.grantDst (by decide : 3 < 5)) x70
  have copy4 : Copied a 4 buf70.read8 :=
    (copy2.next he (by decide) w70).next he (by decide) x70
  have F71 : Fragment e s70 s71 (observe e a (70,.pairOut 2)) := by
    apply one (i := ⟨physical a.preset 70, by cases a.preset <;> decide⟩) ha.1 H70.loaded H70.running H70.pc
    all_goals rw [show (instrs a.preset)[(⟨physical a.preset 70, by cases a.preset <;> decide⟩ : Fin (words a.preset).size).val]! = .stp .W64 (r 16) (r 17) (.Offset (r 9) 16) by cases a.preset <;> rfl]
    · rfl
    · rfl
    · change e.prog.evalInst (.stp .W64 (.gpr 16#5) (.gpr 17#5) (.Offset (.gpr 9#5) 16#64)) s70 = _
      change s70.readReg64 (.gpr 16#5) = _ at R70_16
      change s70.readReg64 (.gpr 17#5) = _ at R70_17
      rw [step_stp _ _ _ _ _ _ _ _ A70 N70 C70_0 C70_1,R70_16,R70_17]
      <;> rfl
    · exact Event.mk.injEq .. |>.mpr ⟨H70.pc,H70.sp,
        congrArg (fun q => [DataAccess.mk true q 8,DataAccess.mk true (q+8) 8]) A70,rfl⟩
  have A71 : get s71 10 + 32 = addr (a.store+24+8*4) := by rw [((K71 10).trans ((K70 10 (by decide)).trans ((K69 10).trans ((K68 10 (by decide)).trans R67_10))))];change addr _ + addr 32 = _;rw [addrSum] <;> rfl
  obtain ⟨C71,V71⟩ := H71.load (he.grantSrc (by decide : 4 < 5)) (frame.source he (by decide : 4 < 5))
  obtain ⟨s72,F72,H72,R72_16,P72,K72⟩ := regStep ha H71 (loadOff 16 10 32) (by cases a.preset <;> decide) (by cases a.preset <;> rfl) 16 (by decide) (addr ((a.checkpoint 4).toNat))
    (by rw [loadField _ _ 16 10 32 (by rw [A71];exact C71),A71,V71])
    rfl rfl (rd e (physical a.preset 71) (a.store+24+8*4)) (Event.mk.injEq .. |>.mpr ⟨H71.pc,H71.sp,congrArg (fun q => [DataAccess.mk false q 8]) A71,rfl⟩)
  have A72 : get s72 9 + 32 = addr (a.store+216+8*4) := by
    rw [((K72 9 (by decide) (by decide)).trans ((K71 9).trans ((K70 9 (by decide)).trans ((K69 9).trans ((K68 9 (by decide)).trans ((K67 9 (by decide) (by decide)).trans R66_9))))))]
    change addr _ + addr 32 = _
    rw [addrSum]
  obtain ⟨C72,Hwrite72,store72⟩ := H72.store ha (v := (a.checkpoint 4).toNat) (he.grantDst (by decide : 4 < 5)) (UInt64.toNat_lt _)
  let mem72 := s72.mem.write64 (addr (a.store+216+8*4)) (addr ((a.checkpoint 4).toNat))
  let s73 := (s72.setMem mem72).advancePC
  have H73 : Ready e mem72.read8 a (physical a.preset 73) s73 := Hwrite72.inc
  have K73 (k : Nat) : get s73 k = get s72 k := rfl
  have F73 : Fragment e s72 s73 (wr e (physical a.preset 72) (a.store+216+8*4)) := by
    apply one (i := ⟨physical a.preset 72, by cases a.preset <;> decide⟩) ha.1 H72.loaded H72.running H72.pc
    all_goals rw [show (instrs a.preset)[(⟨physical a.preset 72, by cases a.preset <;> decide⟩ : Fin (words a.preset).size).val]! = save 16 9 32 by cases a.preset <;> rfl]
    · rfl
    · rfl
    · rw [storeAt _ _ 16 9 32 (by rw [A72];exact C72),A72,R72_16]
    · exact Event.mk.injEq .. |>.mpr ⟨H72.pc,H72.sp,congrArg (fun q => [DataAccess.mk true q 8]) A72,rfl⟩
  have frame := frame.put (he.grantDst (by decide : 4 < 5)) store72
  have data := (copy4.next he (by decide) store72).finish
  obtain ⟨f,walk,post⟩ := rest mem72.read8 s73 H73 frame data
  exact ⟨f,F66 _ _ (F67 _ _ (F68 _ _ (F69 _ _ (F70 _ _ (F71 _ _ (F72 _ _ (F73 _ _ (walk)))))))),post⟩

private theorem shortStore (ha : admitted e m a) (he : Entry m a)
    (h0 : a.count < a.size)
    {tail : List Row} (rest : (W e m a) (.p16) tail) :
    (W e m a) (.p0) (shortStorePath a.preset .arm ++ tail) := by
  cases hp : a.preset with
  | mainnet => exact shortStoremainnet hp ha he h0 rest
  | minimal => exact shortStoreminimal hp ha he h0 rest

private theorem hasRoom (ha : admitted e m a) (he : Entry m a)
    (h0 : a.size ≤ a.count)
    {tail : List Row} (rest : (W e m a) (.p1) tail) :
    (W e m a) (.p0) (hasRoomPath a.preset .arm ++ tail) := by
  cases hp : a.preset with
  | mainnet => exact hasRoommainnet hp ha he h0 rest
  | minimal => exact hasRoomminimal hp ha he h0 rest

private theorem succeed (ha : admitted e m a) (_he : Entry m a)
    (h0 : Status.OK = status a) :
    (W e m a) (.p14) (succeedPath .arm) := by
  intro b s H frame data
  obtain ⟨u,frag,B,zero,_,_⟩ := regStep ha H (movZ 0 0) (by cases a.preset <;> decide)
    (by cases a.preset <;> rfl) 0 (by decide) 0 (movZStep _ _ _ _) rfl rfl (quiet e (physical a.preset 73))
    (Event.mk.injEq .. |>.mpr ⟨H.pc,H.sp,rfl,rfl⟩)
  let f := u.setPC (ret e)
  have last : e.prog.evalInst retInst u = f := by
    rw [retStep,B.saved 30 (by decide) (by decide)];rfl
  have hit := fetch (s := u) (i := ⟨physical a.preset 74,by cases a.preset <;> decide⟩) ha.1 B.loaded B.pc
  rw [show (instrs a.preset)[(⟨physical a.preset 74, by cases a.preset <;> decide⟩ : Fin (words a.preset).size).val]! = retInst by cases a.preset <;> rfl] at hit
  have done := DWalk.last (s := u) (prog := e.prog) (mkEv := e.mkEvent) B.running
    hit (by rfl) (by rw [last];exact B.running)
  have obs : e.mkEvent retInst u = quiet e (physical a.preset 74) := by
    rw [ha.1.mkEvent]
    exact Event.mk.injEq .. |>.mpr ⟨B.pc,B.sp,rfl,rfl⟩
  rw [last,obs] at done
  have out : (get f 0).toNat = 0 := by change (get u 0).toNat = _;rw [zero];rfl
  refine ⟨f,frag _ _ done,⟨⟨rfl,B.sp,?_,?_⟩,B.fp⟩,⟨out.trans h0,?_⟩,?_,?_⟩
  · intro j lo up;exact B.saved j (by omega) (by omega)
  · exact B.saved 18 (by decide) (by decide)

  · intro _
    change Published a u.mem.read8
    rw [funext B.kept]
    exact data
  · exact fun q hq => (B.kept q).trans (frame.outside q hq)
  · exact fun h => (h out).elim

private theorem failOverflow (ha : admitted e m a) (_he : Entry m a)
    (h0 : Status.INVALID_OVERFLOW = status a) :
    (W e m a) (.p15) (failOverflowPath .arm) := by
  intro s H
  obtain ⟨u,frag,B,zero,_,_⟩ := regStep ha H (movZ 0 4) (by cases a.preset <;> decide)
    (by cases a.preset <;> rfl) 0 (by decide) 4 (movZStep _ _ _ _) rfl rfl (quiet e (physical a.preset 75))
    (Event.mk.injEq .. |>.mpr ⟨H.pc,H.sp,rfl,rfl⟩)
  let f := u.setPC (ret e)
  have last : e.prog.evalInst retInst u = f := by
    rw [retStep,B.saved 30 (by decide) (by decide)];rfl
  have hit := fetch (s := u) (i := ⟨physical a.preset 76,by cases a.preset <;> decide⟩) ha.1 B.loaded B.pc
  rw [show (instrs a.preset)[(⟨physical a.preset 76, by cases a.preset <;> decide⟩ : Fin (words a.preset).size).val]! = retInst by cases a.preset <;> rfl] at hit
  have done := DWalk.last (s := u) (prog := e.prog) (mkEv := e.mkEvent) B.running
    hit (by rfl) (by rw [last];exact B.running)
  have obs : e.mkEvent retInst u = quiet e (physical a.preset 76) := by
    rw [ha.1.mkEvent]
    exact Event.mk.injEq .. |>.mpr ⟨B.pc,B.sp,rfl,rfl⟩
  rw [last,obs] at done
  have out : (get f 0).toNat = 4 := by change (get u 0).toNat = _;rw [zero];rfl
  refine ⟨f,frag _ _ done,⟨⟨rfl,B.sp,?_,?_⟩,B.fp⟩,⟨out.trans h0,?_⟩,?_,?_⟩
  · intro j lo up;exact B.saved j (by omega) (by omega)
  · exact B.saved 18 (by decide) (by decide)

  · rw [out];intro bad;contradiction
  · exact fun q _ => B.kept q
  · exact fun _ q _ => B.kept q

private theorem failShort (ha : admitted e m a) (_he : Entry m a)
    (h0 : Status.BUFFER_TOO_SMALL = status a) :
    (W e m a) (.p16) (failShortPath .arm) := by
  intro s H
  obtain ⟨u,frag,B,zero,_,_⟩ := regStep ha H (movZ 0 1) (by cases a.preset <;> decide)
    (by cases a.preset <;> rfl) 0 (by decide) 1 (movZStep _ _ _ _) rfl rfl (quiet e (physical a.preset 77))
    (Event.mk.injEq .. |>.mpr ⟨H.pc,H.sp,rfl,rfl⟩)
  let f := u.setPC (ret e)
  have last : e.prog.evalInst retInst u = f := by
    rw [retStep,B.saved 30 (by decide) (by decide)];rfl
  have hit := fetch (s := u) (i := ⟨physical a.preset 78,by cases a.preset <;> decide⟩) ha.1 B.loaded B.pc
  rw [show (instrs a.preset)[(⟨physical a.preset 78, by cases a.preset <;> decide⟩ : Fin (words a.preset).size).val]! = retInst by cases a.preset <;> rfl] at hit
  have done := DWalk.last (s := u) (prog := e.prog) (mkEv := e.mkEvent) B.running
    hit (by rfl) (by rw [last];exact B.running)
  have obs : e.mkEvent retInst u = quiet e (physical a.preset 78) := by
    rw [ha.1.mkEvent]
    exact Event.mk.injEq .. |>.mpr ⟨B.pc,B.sp,rfl,rfl⟩
  rw [last,obs] at done
  have out : (get f 0).toNat = 1 := by change (get u 0).toNat = _;rw [zero];rfl
  refine ⟨f,frag _ _ done,⟨⟨rfl,B.sp,?_,?_⟩,B.fp⟩,⟨out.trans h0,?_⟩,?_,?_⟩
  · intro j lo up;exact B.saved j (by omega) (by omega)
  · exact B.saved 18 (by decide) (by decide)

  · rw [out];intro bad;contradiction
  · exact fun q _ => B.kept q
  · exact fun _ q _ => B.kept q
noncomputable def footprint (e : Env) (a : Args) := (schedule a .arm).map (observe e a)

theorem execution (e : Env) (m : Lantern.Reference.Memory) (a : Args)
    (he : Entry m a) (ha : admitted e m a) :
    Runs e m a e.state (footprint e a) := by
  have H0 : Ready e m a 0 e.state :=
    ⟨by simpa [pcAt,ha.1.offset] using ha.2.pc,ha.2.running,rfl,rfl,fun _ _ _ => rfl,
     ha.2.loaded,ha.2.readPerm,fun p hp => (ha.2.writePerm p hp).2,
     ha.2.memory⟩
  have st : Steps a .arm (W e m a) :=
    ⟨shortStore ha he,
     hasRoom ha he,
     startSum ha he,
     scan ha he,
     scanned ha he,
     (fun {_} h0 _ {_} rest => checkActive ha he h0 rest),
     (fun {_} h0 _ _ {_} rest => checkActive ha he h0 rest),
     (fun {_} h0 _ _ _ {_} rest => checkActive ha he h0 rest),
     (fun {_} h0 _ _ _ {_} rest => checkActive ha he h0 rest),
     (fun {_} h0 _ {_} rest => tagActive ha he h0 rest),
     (fun {_} h0 _ _ {_} rest => tagActive ha he h0 rest),
     (fun {_} h0 _ _ _ {_} rest => tagActive ha he h0 rest),
     (fun {_} h0 _ _ _ {_} rest => tagActive ha he h0 rest),
     skip ha he,
     includeBalance ha he,
     overflow ha he,
     advanceSum ha he,
     useFloor ha he,
     useSum ha he,
     saveTotal ha he,
     emit ha he,
     emitted ha he,
     outside ha he,
     inside ha he,
     prepare ha he,
     saveRow ha he,
     copyCheckpoint ha he,
     succeed ha he,
     failOverflow ha he,
     failShort ha he⟩

  exact scheduleRun st e.state H0 (ha.2.argRegs 0 (by simp [argsList]))
    (ha.2.argRegs 1 (by simp [argsList]))

private structure Safe (e : Env) (a : Args) (l : List Event) (fuel : Nat) : Prop where
  sp : ∀ ev ∈ l, ev.low = e.state.sp
  silent : calls e l = []
  accesses : ∀ x ∈ l.flatMap Event.accesses,
    ∀ j, j < x.bytes →
      if x.write then Writable a (x.address + addr j) else Readable a (x.address + addr j)
  steps : l.length ≤ fuel

private theorem safety (e : Env) (m : Lantern.Reference.Memory) (a : Args) (he : Entry m a) :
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

    cases t <;> simp only [observe,quiet,rd,wr,List.mem_singleton,List.not_mem_nil,
      List.mem_cons,or_false] at hx
    · subst x;exact fun _ hj => (he.grantEntries).byte hj
    · subst x;exact fun _ hj => (he.grantCount).byte hj
    · subst x;exact fun _ hj => (he.grantValidators).byte hj
    · subst x;exact fun _ hj => (he.grantLength).byte hj
    · subst x;exact fun _ hj => (he.grantSlot).byte hj
    · subst x;exact fun _ hj => (he.grantTotal).byte hj
    · subst x;exact fun _ hj => (he.grantActivation h).byte hj
    · subst x;exact fun _ hj => (he.grantExiting h).byte hj
    · subst x;exact fun _ hj => (he.grantSlashed h).byte hj
    · subst x;exact fun _ hj => (he.grantBalance h).byte hj
    · subst x;exact fun _ hj => (he.grantFlags h).byte hj
    · subst x;exact fun _ hj => (he.grantSavebal h).byte hj
    · subst x;exact fun _ hj => (he.grantSaveflags h).byte hj
    · subst x;exact fun _ hj => (he.grantSrc h).byte hj
    · subst x;exact fun _ hj => (he.grantDst h).byte hj
    · rename_i i
      change i+1 < 5 at h
      rcases hx with rfl|rfl
      · exact fun _ hj => (he.grantSrc (by omega : i < 5)).byte hj
      · have shift : addr (a.store+24+8*i) + 8 = addr (a.store+24+8*(i+1)) := by
          change addr _ + addr 8 = _
          rw [addrSum,Nat.mul_succ,Nat.add_assoc]
        rw [shift]
        exact fun _ hj => (he.grantSrc h).byte hj
    · rename_i i
      change i+1 < 5 at h
      rcases hx with rfl|rfl
      · exact fun _ hj => (he.grantDst (by omega : i < 5)).byte hj
      · have shift : addr (a.store+216+8*i) + 8 = addr (a.store+216+8*(i+1)) := by
          change addr _ + addr 8 = _
          rw [addrSum,Nat.mul_succ,Nat.add_assoc]
        rw [shift]
        exact fun _ hj => (he.grantDst h).byte hj

private theorem access {e : Env} {m : Lantern.Reference.Memory} {a : Args} (_he : Entry m a)
    {l : List Event} (hs : Safe e a l (stepBound m a))
    (w : Bool) (q : Lantern.Reference.Address) (h : q ∈ dataBytes e w l) :
    if w then contract.writable m a q else contract.readable m a q := by
  obtain ⟨x,hx,hq⟩ := List.mem_flatMap.mp (List.mem_filter.mp h).1
  obtain ⟨hx,hw⟩ := List.mem_filter.mp hx
  rw [← beq_iff_eq.mp hw]
  obtain ⟨j,hj,rfl⟩ := List.mem_map.mp hq
  exact hs.accesses x hx j (List.mem_range.mp hj)

theorem equal : spec.Equal .arm64 stepBound machine := by
  intro e m a he ha
  have hs := safety e m a he
  have runOK := execution e m a he ha
  generalize footprint e a = l at hs runOK
  obtain ⟨t,walk,retOk,result,frame,rollback⟩ := runOK
  refine ⟨⟨t, project e t l, l, walk, rfl⟩, ?_⟩
  intro f run ex
  obtain ⟨trace, hw, rfl⟩ := ex
  obtain ⟨rfl,rfl⟩ := DWalk.unique hw walk
  refine ⟨⟨result, fun q hq => Or.inl (access (e := e) he hs true q hq),
    fun q hq => Or.inl (access (e := e) he hs false q hq), fun q hq _ _ => frame q hq,
    rollback, fun _ => rfl, ?_, ?_, hs.steps, rfl⟩, retOk⟩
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

abbrev ControlTrace := Lantern.Reference.StoreJustifiedCheckpointState.ControlTrace machine controlExecution

theorem controlTrace : ControlTrace := by
  intro e₁ e₂ m₁ m₂ a f₁ f₂ pcs₁ pcs₂ he₁ he₂ ha₁ ha₂ hp hm ex₁ ex₂
  obtain ⟨_, hw₁, _⟩ := execution e₁ m₁ a he₁ ha₁
  obtain ⟨_, hw₂, _⟩ := execution e₂ m₂ a he₂ ha₂
  obtain ⟨t₁, hx₁, rfl⟩ := ex₁
  obtain ⟨t₂, hx₂, rfl⟩ := ex₂
  rw [(DWalk.unique hx₁ hw₁).2, (DWalk.unique hx₂ hw₂).2]
  exact congrArg (List.map Event.pc) (sameLog a hp)

private def sampleArgs : Args :=
  ⟨.minimal,.phase0,0x2000000,0x2010000,0x900,0x2000,0x900,0x2000,0,0,0,
    fun _ => ⟨⟨Vector.replicate 48 0⟩,Vector.replicate 32 0,0,false,0,0,0,0⟩,
    fun _ => 0,fun _ => 0⟩

private def sampleData (q : Lantern.Reference.Address) : BitVec 8 :=
  if q = 0x2000001 ∨ q = 0x2000119 then 9
  else if q = 0x2010001 ∨ q = 0x2011129 then 32 else 0

private theorem sampleRead {q : Lantern.Reference.Address} (hr : Readable sampleArgs q) :
    0x2000000 ≤ q.toNat ∧ q.toNat < 0x2012000 := by
  change (0x2000000 ≤ q.toNat ∧ q.toNat < 0x2000000 + 0x900) ∨
    (0x2010000 ≤ q.toNat ∧ q.toNat < 0x2010000 + 0x2000) at hr
  omega

private theorem sampleWrite {q : Lantern.Reference.Address} (hw : Writable sampleArgs q) :
    0x2000000 ≤ q.toNat ∧ q.toNat < 0x2000900 := by
  rcases hw with hdr|⟨i,hi,_⟩
  · change 0x2000000+216 ≤ q.toNat ∧ q.toNat < 0x2000000+216+48 at hdr
    omega
  · change i < 0 at hi; omega

private def sampleBase : Lantern.Reference.Address := 0x37b040
private def sampleProg : Program := .ofWords sampleBase (words .minimal).toList
private def sampleMem : Arm64.Memory := {
  cells := fun p => if sampleBase.toNat ≤ p.toNat ∧ p.toNat < sampleBase.toNat + 300 then
    some (some Perm.rx, (sampleProg).code[(p - sampleBase).toNat]!)
    else some (some Perm.rw, sampleData p)
}
private def sampleEnv : Env := {
  state := {
    pc := sampleBase
    sp := 0x3000000
    regs := (RegFile.empty.write 0 (addr sampleArgs.store)).write 1 (addr sampleArgs.state)
    mem := (sampleMem)
    status := .Running
  }
  prog := (sampleProg)
  base := sampleBase
  textBytes := 300
  calleeName := fun _ => ""
  mkEvent := event
  stackBytes := 0
  entryOffset := 0
}

private theorem sampleLoaded : (sampleProg).CodeLoaded (sampleMem) := by
  unfold Program.CodeLoaded
  refine ⟨by decide, by decide, ?_⟩
  intro i hi
  change i < 300 at hi
  have hp : (sampleBase + addr i).toNat = 0x37b040 + i := by
    rw [BitVec.toNat_add, BitVec.toNat_ofNat, show sampleBase.toNat = 0x37b040 from rfl,
      Nat.mod_eq_of_lt (by omega : i < 2 ^ 64), Nat.mod_eq_of_lt (by omega)]
  have hi' : (sampleBase + addr i - sampleBase).toNat = i := by
    rw [show sampleBase + addr i - sampleBase = addr i by bv_omega]
    rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]
  have hc : (sampleMem).cells (sampleBase + addr i) = some (some Perm.rx, (sampleProg).code[i]) := by
    simp only [sampleMem, hp, show sampleBase.toNat = 0x37b040 from rfl, hi']
    rw [ite_eq_left (by omega : 0x37b040 ≤ 0x37b040 + i ∧ 0x37b040 + i < 0x37b040 + 300),
      getElem!_pos (sampleProg).code i hi]
  change (sampleMem).read8 (sampleBase + addr i) = _ ∧ (sampleMem).perm (sampleBase + addr i) = some Perm.rx ∧
    (sampleMem).isLazyFree (sampleBase + addr i) = false
  simp [Arm64.Memory.read8, Arm64.Memory.perm, Arm64.Memory.isLazyFree, hc] <;> exact ⟨rfl, rfl⟩

private theorem samplePerm (q : Lantern.Reference.Address) (hq : 0x37b040 + 300 ≤ q.toNat) :
    (sampleMem).canRead q 1 = true ∧ (sampleMem).canWrite q 1 = true := by
  have hc : (sampleMem).cells q = some (some Perm.rw, sampleData q) := by
    change (if 0x37b040 ≤ q.toNat ∧ q.toNat < 0x37b040 + 300 then _ else _) = _
    rw [ite_eq_right (by omega : ¬(0x37b040 ≤ q.toNat ∧ q.toNat < 0x37b040 + 300))]
  simp only [Arm64.Memory.canRead, Arm64.Memory.canWrite, Arm64.Memory.allPerm, Arm64.Memory.allNoLazyFree,
    Arm64.Memory.perm, Arm64.Memory.isLazyFree, hc]
  exact ⟨rfl, rfl⟩

theorem nonVacuity : ∃ e m a, contract.entry m a ∧ (machine).admissible e m a := by
  refine ⟨(sampleEnv), (sampleMem).read8, sampleArgs, ?_, ?_⟩
  · change Entry (sampleMem).read8 sampleArgs
    constructor
    case checkpoint =>
      intro i hi
      change i < 5 at hi
      match i with
      | 0 | 1 | 2 | 3 | 4 => rfl
      | _+5 => omega
    case flags | balance | slashed | activation | exiting =>
      intro i hi;change i < 0 at hi;omega
    all_goals first | rfl | (unfold Fits;decide) | (unfold Apart;decide) | decide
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
      | 0 | 1 => rfl
      | _ + 2 => change _ < 2 at hi; omega
    · intro q hq
      change 0x3000000 - 0 ≤ q.toNat ∧ q.toNat < 0x3000000 at hq
      omega
    · intro q hq h

      have := sampleWrite hq
      change 0x37b040 ≤ q.toNat ∧ q.toNat < 0x37b040 + 300 at h
      omega
    · intro q hq
      change 0x3000000 - 0 ≤ q.toNat ∧ q.toNat < 0x3000000 at hq
      omega
    · intro q hq
      have := sampleRead hq
      exact (samplePerm q (by omega)).1
    · intro q hq
      have := sampleWrite hq
      exact samplePerm q (by omega)

end Lantern.ARM64.StoreJustifiedCheckpointState
