import LanternReference.NodeRewardEntry
import LanternProofs.ARM64.lantern_seen_size.TailOps
import LanternReference.NodeColumnsHeld
import LanternModels.ARM64.lantern_node_columns_heldImage
import LanternProofs.ARM64.lantern_app_store_slot.Loop

namespace Lantern.ARM64.NodeColumnsHeld

open Arm64 Lantern.Contract Lantern.Models Lantern.Models.ARM64
open Lantern.Reference Lantern.Reference.NodeColumnsHeld
open Lantern.Proofs.ARM64.Contract Lantern.Proofs.ARM64.Helpers Lantern.Proofs.ARM64.Helpers.Mem
open Lantern.Proofs.ARM64.lantern_app_store_slot
  (r get put load movZ regOp retInst event loadStep movZStep immOp subResult cmpStep subC subZ addRegStep subRegStep retStep
    getPutSame getPutOther getNext getPc pcAt advancePcAt pcForward)

set_option linter.unusedSimpArgs false
set_option maxHeartbeats 500000
set_option maxRecDepth 16000

private abbrev contract := spec


abbrev stepBound (_ : Lantern.Reference.Memory) (a : Args) : Nat := 39*a.count+17

abbrev words := lantern_node_columns_held.words0


private abbrev field (dst base : Nat) (off : BitVec 64) : Instr :=
  .ldr .W64 .X64 false (r dst) (.Offset (r base) off)
private abbrev ones : Instr := .moveWide .W64 .MOVN (r 12) 0 0
private abbrev setEq (d : Nat) : Instr := .condSelect .W64 .CSINC (r d) .xzr .xzr .NE
private abbrev shl (d : Nat) : Instr := .dataProc2 .W64 .LSLV (r d) (r d) (r 13)
open Lantern.Proofs.ARM64.lantern_seen_size (lsr lsrStep)
private def publish (src : Reg) (base : Nat) (off : BitVec 64) : Instr :=
  .str .X64 src (.Offset (r base) off)

private abbrev tagDiff : Instr := .logicalShift .W64 .EOR (r 10) (r 10) (r 11) .LSL 0
private abbrev stateDiff : Instr := .logicalShift .W64 .EOR (r 11) (r 11) (r 12) .LSL 0
private abbrev combine : Instr := .logicalShift .W64 .ORR (r 10) (r 10) (r 11) .LSL 0

private abbrev logic27 : Instr := .logicalShift .W64 .ORR (r 12) (r 10) (r 11) .LSL 0
private abbrev logic31 : Instr := .logicalShift .W64 .ORR (r 14) (r 14) (r 12) .LSL 0
private abbrev logic38 : Instr := .logicalShift .W64 .ORR (r 15) (r 15) (r 11) .LSL 0
private abbrev logic45 : Instr := .logicalShift .W64 .EOR (r 14) (r 14) (r 12) .LSL 0
private abbrev logic46 : Instr := .logicalShift .W64 .EOR (r 15) (r 15) (r 12) .LSL 0
private abbrev logic47 : Instr := .logicalShift .W64 .AND (r 14) (r 14) (r 10) .LSL 0
private abbrev logic48 : Instr := .logicalShift .W64 .AND (r 15) (r 15) (r 11) .LSL 0

def instrs : Array Instr :=
  #[movZ 9 0, movZ 14 0, movZ 15 0, field 10 2 8,
    regOp .SUBS .xzr (r 9) (r 10), .bCond .CS 148, field 10 0 0,
    field 11 1 0, tagDiff, field 11 0 8,
    field 12 1 8, stateDiff, combine,
    field 11 0 16, field 12 1 16, stateDiff,
    combine, field 11 0 24, field 12 1 24,
    stateDiff, combine, field 11 0 56,
    movZ 12 2, stateDiff, combine,
    field 13 0 32, lsr 11 13 6, logic27,
    regOp .SUBS .xzr (r 12) .xzr, setEq 12, shl 12, logic31,
    movZ 12 1, stateDiff, combine,
    regOp .SUBS .xzr (r 10) .xzr, setEq 11, shl 11, logic38,
    immOp .ADD 0 0 72, immOp .ADD 9 9 1, .b (-152),
    field 10 2 184, field 11 2 192, ones, logic45, logic46, logic47, logic48,
    publish (r 14) 3 0, publish (r 15) 3 8, movZ 0 0, retInst]

theorem decoded (i : Fin 53) : decode (words)[i.val]! = some (instrs)[i.val]! := by decide +revert

def program (e : Env) : Program := .ofWords e.base (words).toList

structure Image (e : Env) : Prop where
  offset : e.entryOffset = 0
  size : e.textBytes = 212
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
    (placed : e.prog.CodeLoaded s.mem) {i : Fin 53} (pc : s.pc = pcAt e i.val) :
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

private theorem storeStep (p : Program) (s : State) (src : Reg) (base : Nat) (off : BitVec 64)
    (hc : s.mem.canWrite (get s base + off) 8 = true) :
    p.evalInst (publish src base off) s =
      (s.setMem (s.mem.write64 (get s base + off) (s.readReg64 src))).advancePC := by
  change s.mem.canWrite (s.readReg64 (.gpr (BitVec.ofNat 5 base)) + off) 8 = true at hc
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
  have hsize : e.prog.code.length = 212 := by
    rw [h.prog, program, ofWords_code_length]
    decide
  have hbase : e.prog.base = e.base := by rw [h.prog, program]; rfl
  have hout : ¬Within out 8 (e.prog.base + addr i) := fun hw => by
    apply apart _ hw
    rw [hbase, hsize] at hfit
    have hi' : i < 212 := hsize ▸ hi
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

private theorem one {e : Env} {s t : State} {ev : Event} {i : Fin 53}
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
  root : get s 1 = addr a.root
  right : get s 2 = addr a.query
  out : get s 3 = addr a.out
  saved : ∀ k, 18 ≤ k → k ≤ 30 → get s k = get e.state k

def quiet (e : Env) (i : Nat) : Event := ⟨pcAt e i, e.state.sp, [], none⟩


def writeLog (e : Env) (i p : Nat) : Event :=
  ⟨pcAt e i,e.state.sp,[⟨true,addr p,8⟩],none⟩

def finishLog (e : Env) (a : Args) :=
  [writeLog e 49 a.out,writeLog e 50 (a.out+8),quiet e 51,quiet e 52]

private def Post (m : Lantern.Reference.Memory) (a : Args) (n : Nat × Nat)
    (status : Nat) (f : Lantern.Reference.Memory) : Prop :=
  status = Status.OK ∧ (HoldsU64 f a.out n.1 ∧ HoldsU64 f (a.out+8) n.2) ∧
    (∀ p, ¬Within a.out 16 p → f p = m p)

private def Runs (e : Env) (m : Lantern.Reference.Memory) (a : Args) (s : State)
    (n : Nat × Nat) (log : List Event) : Prop :=
  ∃ f, DWalk e.prog e.mkEvent 0 s f log ∧ machine.returned e f ∧
    Post m a n (get f 0).toNat f.mem.read8

private theorem apartReg {k j : Nat} (lo : 18 ≤ k) (hi : k ≤ 30) (small : j < 18) :
    BitVec.ofNat 5 k ≠ BitVec.ofNat 5 j := by
  intro heq
  have h := congrArg BitVec.toNat heq
  simp only [BitVec.toNat_ofNat] at h
  omega

private theorem bump (p : Program) (s : State) :
    p.evalInst (immOp .ADD 9 9 1) s = (put s 9 (get s 9 + 1)).advancePC := by
  simp [Program.evalInst, execInstWithSvc, evalAddSub, State.writeReg,
    State.readReg, addWithCarry64_false_res]


private structure Writing (e : Env) (a : Args) (n : Nat) (s : State) : Prop where
  pc : s.pc = pcAt e n
  running : s.status = .Running
  sp : s.sp = e.state.sp
  fp : floatingState s = floatingState e.state
  saved : ∀ k, 18 ≤ k → k ≤ 30 → get s k = get e.state k
  loaded : e.prog.CodeLoaded s.mem
  write : ∀ p, Within a.out 16 p → s.mem.canWrite p 1 = true

private theorem Ready.writing {e : Env} {a : Args} {m : Lantern.Reference.Memory}
    (ha : admitted e m a) {i : Nat} {s : State} (h : Ready e a i s) : Writing e a i s := by
  refine ⟨h.pc,h.running,h.sp,h.fp,h.saved,h.mem.symm ▸ ha.2.loaded,?_⟩
  intro p hp
  rw [h.mem]
  exact (ha.2.writePerm p hp).2

private theorem store {e : Env} {s : State} {a : Args} {m : Lantern.Reference.Memory}
    (ha : admitted e m a) {i : Nat} (h : Writing e a i s)
    (src : Reg) (base off p v : Nat) (hi : i < 53)
    (ins : instrs[i]! = publish src base (addr off))
    (loc : get s base + addr off = addr p) (val : s.readReg64 src = addr v)
    (hf : Fits p 8) (hv : v < 2^64) (allow : ∀ q, Within p 8 q → Within a.out 16 q) :
    let u := (s.setMem (s.mem.write64 (addr p) (addr v))).advancePC
    Fragment e s u (writeLog e i p) ∧ Writing e a (i+1) u ∧
      NodeRewardEntry.Write s.mem.read8 p v u.mem.read8 := by
  intro u
  have hw : s.mem.canWrite (get s base + addr off) 8 = true := by
    rw [loc]
    exact canWrite8_of_canWrite1 _ _ (fun _ hj => h.write _ (allow _
      (addr_within_sub hf (by decide : 0+8 ≤ 8) hj)))
  refine ⟨?_,⟨advancePcAt (s := s.setMem _) h.pc,h.running,h.sp,h.fp,h.saved,?_,?_⟩,?_⟩
  · apply one (s := s) (i := ⟨i,hi⟩) ha.1 h.loaded h.running h.pc
    all_goals simp only [ins]
    · rfl
    · rfl
    · rw [storeStep _ _ _ _ _ hw,loc,val]
    · exact Event.mk.injEq .. |>.mpr ⟨h.pc,h.sp,congrArg (fun p => [DataAccess.mk true p 8]) loc,rfl⟩
  · exact codeAfterStore ha.1 hf (addr v) (fun p hp => ha.2.dataApart p (allow p hp)) h.loaded
  · intro q hq
    change (s.mem.write64 (addr p) (addr v)).canWrite q 1 = true
    simpa only [Arm64.Memory.canWrite,Arm64.Memory.allPerm,perm_write64] using h.write q hq
  · exact ⟨⟨hv,(readLE_write64 s.mem p (addr v) hf).trans (Nat.mod_eq_of_lt hv)⟩,
      read8_write64_outside s.mem p hf (addr v)⟩

private theorem close {e : Env} {m : Lantern.Reference.Memory} {a : Args}
    (ha : admitted e m a) {b : State} {k : Nat} (h : Writing e a k b)
    (n : Nat × Nat) (v : BitVec 16) (ok : Post m a n v.toNat b.mem.read8)
    (lim : k+1 < 53) (ins : instrs[k]! = movZ 0 v) (retI : instrs[k+1]! = retInst) :
    Runs e m a b n [quiet e k, quiet e (k+1)] := by
  let d := (put b 0 (v.zeroExtend 64)).advancePC
  let f := d.setPC (ret e)
  have pd : d.pc = pcAt e (k+1) := advancePcAt (s := put b 0 _) h.pc
  have start : Fragment e b d (quiet e k) := by
    apply one (s := b) (i := ⟨k,by omega⟩) ha.1 h.loaded h.running h.pc
    all_goals simp only [ins]
    · rfl
    · rfl
    · exact movZStep e.prog b 0 v
    · exact Event.mk.injEq .. |>.mpr ⟨h.pc,h.sp,rfl,rfl⟩
  have saved (j : Nat) (lo : 18 ≤ j) (up : j ≤ 30) : get d j = get e.state j := by
    simp only [d,getNext,getPutOther _ _ _ _ (apartReg lo up (by decide : 0 < 18))]
    exact h.saved j lo up
  have last : e.prog.evalInst retInst d = f := by
    rw [retStep,saved 30 (by decide) (by decide)]
    rfl
  have hit := fetch (s := d) (i := ⟨k+1,lim⟩) ha.1 h.loaded pd
  simp only [retI] at hit
  have done := DWalk.last (s := d) (prog := e.prog) (mkEv := e.mkEvent) h.running
    hit (by rfl) (by rw [last]; exact h.running)
  have obs : e.mkEvent retInst d = quiet e (k+1) := by
    rw [ha.1.mkEvent]
    exact Event.mk.injEq .. |>.mpr ⟨pd,h.sp,rfl,rfl⟩
  rw [last,obs] at done
  refine ⟨f,start _ _ done,⟨⟨rfl,h.sp,?_,?_⟩,h.fp⟩,?_⟩
  · intro j lo up
    exact saved j (by omega) (by omega)
  · exact saved 18 (by decide) (by decide)
  · simp only [f,d,getPc,getNext,getPutSame _ 0 _ (by decide)]
    have hv : (v.zeroExtend 64).toNat = v.toNat := by bv_omega
    rw [hv]
    exact ok

private theorem finish {e : Env} {m : Lantern.Reference.Memory} {a : Args}
    (he : Entry m a) (ha : admitted e m a) {b : State} (h : Writing e a 49 b)
    (i n : Nat) (hi : i < 2^64) (hn : n < 2^64) (ix : get b 14 = addr i)
    (count : get b 15 = addr n) (out : get b 3 = addr a.out) (mem : b.mem = e.state.mem) :
    Runs e m a b (i,n) (finishLog e a) := by
  have fit := he.outFits
  unfold Fits at fit
  obtain ⟨first,B,w⟩ := store ha h (r 14) 3 0 a.out i (by decide) rfl
    (by rw [out];exact BitVec.add_zero _) ix (by unfold Fits;omega) hi
    (fun q hq => by unfold Within at *;omega)
  obtain ⟨second,C,v⟩ := store ha B (r 15) 3 8 (a.out+8) n (by decide) rfl
    (by change get b 3 + _ = _;rw [out,← BitVec.ofNat_add]) count
    (by unfold Fits;omega) hn (fun q hq => by unfold Within at *;omega)
  obtain ⟨f,walk,post⟩ := close ha C (i,n) 0
    ⟨rfl,⟨v.keep w.holds (by unfold Fits;omega) (by unfold Apart;omega),v.holds⟩,fun q hq =>
      (v.frame q (by unfold Within at *;omega)).trans ((w.frame q (by unfold Within at *;omega)).trans
        (by rw [mem,ha.2.memory]))⟩ (by decide) rfl rfl
  exact ⟨f,first _ _ (second _ _ walk),post⟩

private theorem condEQ (x y : BitVec 64) :
    ConditionHolds .EQ (AddWithCarry64 x (~~~y) true).2 = decide (x = y) := by
  simp only [ConditionHolds, subZ]
  apply Bool.eq_iff_iff.mpr
  simp only [beq_iff_eq, decide_eq_true_eq]
  bv_omega



def readLog (e : Env) (i p : Nat) : Event :=
  ⟨pcAt e i,e.state.sp,[⟨false,addr p,8⟩],none⟩


private theorem tagDiffStep (p : Program) (s : State) : p.evalInst tagDiff s =
    (put s 10 (get s 10 ^^^ get s 11)).advancePC := by
  simp [Program.evalInst,execInstWithSvc,shiftVal,shift64,evalLogical,State.readReg,State.writeReg]

private theorem stateDiffStep (p : Program) (s : State) : p.evalInst stateDiff s =
    (put s 11 (get s 11 ^^^ get s 12)).advancePC := by
  simp [Program.evalInst,execInstWithSvc,shiftVal,shift64,evalLogical,State.readReg,State.writeReg]

private theorem combineStep (p : Program) (s : State) : p.evalInst combine s =
    (put s 10 (get s 10 ||| get s 11)).advancePC := by
  simp [Program.evalInst,execInstWithSvc,shiftVal,shift64,evalLogical,State.readReg,State.writeReg]

private theorem logic27Step (p : Program) (s : State) : p.evalInst logic27 s =
    (put s 12 (get s 10 ||| get s 11)).advancePC := by
  simp [Program.evalInst,execInstWithSvc,shiftVal,shift64,evalLogical,State.readReg,State.writeReg]

private theorem logic31Step (p : Program) (s : State) : p.evalInst logic31 s =
    (put s 14 (get s 14 ||| get s 12)).advancePC := by
  simp [Program.evalInst,execInstWithSvc,shiftVal,shift64,evalLogical,State.readReg,State.writeReg]

private theorem logic38Step (p : Program) (s : State) : p.evalInst logic38 s =
    (put s 15 (get s 15 ||| get s 11)).advancePC := by
  simp [Program.evalInst,execInstWithSvc,shiftVal,shift64,evalLogical,State.readReg,State.writeReg]

private theorem logic45Step (p : Program) (s : State) : p.evalInst logic45 s =
    (put s 14 (get s 14 ^^^ get s 12)).advancePC := by
  simp [Program.evalInst,execInstWithSvc,shiftVal,shift64,evalLogical,State.readReg,State.writeReg]

private theorem logic46Step (p : Program) (s : State) : p.evalInst logic46 s =
    (put s 15 (get s 15 ^^^ get s 12)).advancePC := by
  simp [Program.evalInst,execInstWithSvc,shiftVal,shift64,evalLogical,State.readReg,State.writeReg]

private theorem logic47Step (p : Program) (s : State) : p.evalInst logic47 s =
    (put s 14 (get s 14 &&& get s 10)).advancePC := by
  simp [Program.evalInst,execInstWithSvc,shiftVal,shift64,evalLogical,State.readReg,State.writeReg]

private theorem logic48Step (p : Program) (s : State) : p.evalInst logic48 s =
    (put s 15 (get s 15 &&& get s 11)).advancePC := by
  simp [Program.evalInst,execInstWithSvc,shiftVal,shift64,evalLogical,State.readReg,State.writeReg]

private theorem shlStep (p : Program) (s : State) (d : Nat) : p.evalInst (shl d) s =
    (put s d (get s d <<< ((get s 13).toNat % 64))).advancePC := by rfl

private theorem onesStep (p : Program) (s : State) : p.evalInst ones s =
    (put s 12 (BitVec.allOnes 64)).advancePC := by rfl

private theorem moveRow (p : Program) (s : State) :
    p.evalInst (immOp .ADD 0 0 72) s = (put s 0 (get s 0 + addr 72)).advancePC := by
  simp [Program.evalInst, execInstWithSvc, evalAddSub, State.writeReg,
    State.readReg, addWithCarry64_false_res]
  <;> rfl

private theorem compareLow (p : Program) (s : State) :
    p.evalInst (regOp .SUBS .xzr (r 12) .xzr) s =
      (s.setPState (AddWithCarry64 (get s 12) (~~~0#64) true).2).advancePC := by rfl

private theorem compareZero (p : Program) (s : State) :
    p.evalInst (regOp .SUBS .xzr (r 10) .xzr) s =
      (s.setPState (AddWithCarry64 (get s 10) (~~~0#64) true).2).advancePC := by rfl

private theorem setEqStep (p : Program) (s : State) (d : Nat) (x y : BitVec 64)
    (hp : s.pstate = (AddWithCarry64 x (~~~y) true).2) :
    p.evalInst (setEq d) s = (put s d (if x = y then 1#64 else 0#64)).advancePC := by
  have hz := condEQ x y
  simp only [ConditionHolds] at hz
  simp [Program.evalInst, execInstWithSvc, execCondSelect, ConditionHolds, State.readReg, State.writeReg,
    hp, hz]
  <;> split <;> simp_all <;> rfl

def scan (e : Env) (a : Args) : Nat → Nat → List Event
  | _, 0 => readLog e 3 (a.query+8) :: quiet e 4 :: quiet e 5 ::
      readLog e 42 (a.query+184) :: readLog e 43 (a.query+192) ::
      quiet e 44 :: quiet e 45 :: quiet e 46 :: quiet e 47 ::
      quiet e 48 :: finishLog e a
  | i, n+1 => readLog e 3 (a.query+8) :: quiet e 4 :: quiet e 5 ::
      readLog e 6 (atIndex a i+0) :: readLog e 7 (a.root+0) :: quiet e 8 ::
      readLog e 9 (atIndex a i+8) :: readLog e 10 (a.root+8) :: quiet e 11 ::
      quiet e 12 :: readLog e 13 (atIndex a i+16) :: readLog e 14 (a.root+16) ::
      quiet e 15 :: quiet e 16 :: readLog e 17 (atIndex a i+24) ::
      readLog e 18 (a.root+24) :: quiet e 19 :: quiet e 20 ::
      readLog e 21 (atIndex a i+56) :: quiet e 22 :: quiet e 23 ::
      quiet e 24 :: readLog e 25 (atIndex a i+32) :: quiet e 26 ::
      quiet e 27 :: quiet e 28 :: quiet e 29 :: quiet e 30 ::
      quiet e 31 :: quiet e 32 :: quiet e 33 :: quiet e 34 ::
      quiet e 35 :: quiet e 36 :: quiet e 37 :: quiet e 38 ::
      quiet e 39 :: quiet e 40 :: quiet e 41 :: scan e a (i+1) n

private theorem readStep {e : Env} {m : Lantern.Reference.Memory} {a : Args}
    (ha : admitted e m a) {s : State} {i : Nat} (h : Ready e a i s)
    (dst base off p : Nat) (small : dst = 10 ∨ dst = 11 ∨ dst = 12 ∨ dst = 13)
    (hi : i < 53) (op : instrs[i]! = field dst base (addr off))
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
  · refine ⟨advancePcAt (s := put s dst _) h.pc,h.running,h.mem,h.sp,h.fp,?_,?_,?_,?_⟩
    · simp only [b,getNext,getPutOther _ _ _ _ (show 1#5 ≠ BitVec.ofNat 5 dst by
        rcases small with rfl|rfl|rfl|rfl <;> decide),h.root]
    · simp only [b,getNext,getPutOther _ _ _ _ (show 2#5 ≠ BitVec.ofNat 5 dst by
        rcases small with rfl|rfl|rfl|rfl <;> decide),h.right]
    · simp only [b,getNext,getPutOther _ _ _ _ (show 3#5 ≠ BitVec.ofNat 5 dst by
        rcases small with rfl|rfl|rfl|rfl <;> decide),h.out]
    · intro j lo up
      simp only [b,getNext,getPutOther _ _ _ _ (apartReg lo up (show dst < 18 by omega)),h.saved j lo up]

private theorem logicalStep {e : Env} {m : Lantern.Reference.Memory} {a : Args}
    (ha : admitted e m a) {s : State} {i : Nat} (h : Ready e a i s)
    (dst : Nat) (v : BitVec 64) (small : dst = 0 ∨ dst = 9 ∨ dst = 10 ∨ dst = 11 ∨ dst = 12 ∨ dst = 14 ∨ dst = 15)
    (hi : i < 53) (op : Instr) (hw : instrs[i]! = op)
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
  · refine ⟨advancePcAt (s := put s dst _) h.pc,h.running,h.mem,h.sp,h.fp,?_,?_,?_,?_⟩
    · simp only [b,getNext,getPutOther _ _ _ _ (show 1#5 ≠ BitVec.ofNat 5 dst by
        rcases small with rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> decide),h.root]
    · simp only [b,getNext,getPutOther _ _ _ _ (show 2#5 ≠ BitVec.ofNat 5 dst by
        rcases small with rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> decide),h.right]
    · simp only [b,getNext,getPutOther _ _ _ _ (show 3#5 ≠ BitVec.ofNat 5 dst by
        rcases small with rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> decide),h.out]
    · intro j lo up
      simp only [b,getNext,getPutOther _ _ _ _ (apartReg lo up (show dst < 18 by omega)),h.saved j lo up]


private theorem conclude {e : Env} {m : Lantern.Reference.Memory} {a : Args}
    (he : Entry m a) (ha : admitted e m a) (s42 : State) (H42 : Ready e a 42 s42)
    (lo hi : BitVec 64) (bits : get s42 14 = lo) (moreBits : get s42 15 = hi) :
    Runs e m a s42 (answer m a lo hi) (readLog e 42 (a.query+184) :: readLog e 43 (a.query+192) ::
      quiet e 44 :: quiet e 45 :: quiet e 46 :: quiet e 47 ::
      quiet e 48 :: finishLog e a) := by
  let s43 := (put s42 10 (addr (u64At m (a.query+184)))).advancePC
  obtain ⟨step42,H43⟩ := readStep ha (s := s42) H42 10 2 184 (a.query+184)
    (by decide) (by decide) rfl (by rw [H42.right,← BitVec.ofNat_add])
    (fun _ hj => Or.inr (Or.inl (addr_within_sub he.queryFit (by decide : 184+8 ≤ 200) hj)))
  let s44 := (put s43 11 (addr (u64At m (a.query+192)))).advancePC
  obtain ⟨step43,H44⟩ := readStep ha (s := s43) H43 11 2 192 (a.query+192)
    (by decide) (by decide) rfl (by rw [H43.right,← BitVec.ofNat_add])
    (fun _ hj => Or.inr (Or.inl (addr_within_sub he.queryFit (by decide : 192+8 ≤ 200) hj)))
  let s45 := (put s44 12 (BitVec.allOnes 64)).advancePC
  have eval44 : e.prog.evalInst (ones) s44 = s45 := by
    exact onesStep ..
  obtain ⟨step44,H45⟩ := logicalStep ha (s := s44) H44 12 (BitVec.allOnes 64)
    (by decide) (by decide) (ones) rfl eval44 (Event.mk.injEq .. |>.mpr ⟨H44.pc,H44.sp,rfl,rfl⟩) rfl rfl
  let s46 := (put s45 14 ((lo ^^^ BitVec.allOnes 64))).advancePC
  have eval45 : e.prog.evalInst (logic45) s45 = s46 := by
    rw [logic45Step]
    simp (config := {decide := true}) only [s45, s44, s43, getPc, getPS, getNext, getPutSame, getPutOther, s46, bits]
    <;> rfl
  obtain ⟨step45,H46⟩ := logicalStep ha (s := s45) H45 14 ((lo ^^^ BitVec.allOnes 64))
    (by decide) (by decide) (logic45) rfl eval45 (Event.mk.injEq .. |>.mpr ⟨H45.pc,H45.sp,rfl,rfl⟩) rfl rfl
  let s47 := (put s46 15 ((hi ^^^ BitVec.allOnes 64))).advancePC
  have eval46 : e.prog.evalInst (logic46) s46 = s47 := by
    rw [logic46Step]
    simp (config := {decide := true}) only [s46, s45, s44, s43, getPc, getPS, getNext, getPutSame, getPutOther, s47, moreBits]
    <;> rfl
  obtain ⟨step46,H47⟩ := logicalStep ha (s := s46) H46 15 ((hi ^^^ BitVec.allOnes 64))
    (by decide) (by decide) (logic46) rfl eval46 (Event.mk.injEq .. |>.mpr ⟨H46.pc,H46.sp,rfl,rfl⟩) rfl rfl
  let s48 := (put s47 14 ((lo ^^^ BitVec.allOnes 64) &&& sample m a false)).advancePC
  have eval47 : e.prog.evalInst (logic47) s47 = s48 := by
    rw [logic47Step]
    simp (config := {decide := true}) only [s47, s46, s45, s44, s43, getPc, getPS, getNext, getPutSame, getPutOther, s48, bits]
    <;> rfl
  obtain ⟨step47,H48⟩ := logicalStep ha (s := s47) H47 14 ((lo ^^^ BitVec.allOnes 64) &&& sample m a false)
    (by decide) (by decide) (logic47) rfl eval47 (Event.mk.injEq .. |>.mpr ⟨H47.pc,H47.sp,rfl,rfl⟩) rfl rfl
  let s49 := (put s48 15 ((hi ^^^ BitVec.allOnes 64) &&& sample m a true)).advancePC
  have eval48 : e.prog.evalInst (logic48) s48 = s49 := by
    rw [logic48Step]
    simp (config := {decide := true}) only [s48, s47, s46, s45, s44, s43, getPc, getPS, getNext, getPutSame, getPutOther, s49, moreBits]
    <;> rfl
  obtain ⟨step48,H49⟩ := logicalStep ha (s := s48) H48 15 ((hi ^^^ BitVec.allOnes 64) &&& sample m a true)
    (by decide) (by decide) (logic48) rfl eval48 (Event.mk.injEq .. |>.mpr ⟨H48.pc,H48.sp,rfl,rfl⟩) rfl rfl
  let low := (lo ^^^ BitVec.allOnes 64) &&& sample m a false
  let high := (hi ^^^ BitVec.allOnes 64) &&& sample m a true
  obtain ⟨f,walk,post⟩ := finish he ha (H49.writing ha) low.toNat high.toNat low.isLt high.isLt
    (by simp (config := {decide := true}) only [s49, s48, s47, getPc, getPS, getNext, getPutSame, getPutOther, low, BitVec.ofNat_toNat] <;> rfl) (by simp (config := {decide := true}) only [s49, s48, getPc, getPS, getNext, getPutSame, getPutOther, high, BitVec.ofNat_toNat] <;> rfl) H49.out H49.mem
  exact ⟨f,step42 _ _ (step43 _ _ (step44 _ _ (step45 _ _ (step46 _ _ (step47 _ _ (step48 _ _ (walk))))))),post⟩

private theorem back {e : Env} {a : Args} {s : State} (h : Ready e a 41 s) (off : BitVec 64)
    (hoff : addr (4*41) + off = addr (4*3)) : Ready e a 3 (s.setPC (s.pc + off)) :=
  by
    refine ⟨pcForward (i := 41) (j := 3) h.pc off hoff,?_,?_,?_,?_,?_,?_,?_,?_⟩
    · exact h.running
    · exact h.mem
    · exact h.sp
    · exact h.fp
    · rw [getPc,h.root]
    · rw [getPc,h.right]
    · rw [getPc,h.out]
    · intro k hk hlo
      rw [getPc,h.saved k hk hlo]

private theorem scan32 {e : Env} {m : Lantern.Reference.Memory} {a : Args}
    (_he : Entry m a) (ha : admitted e m a) (i n : Nat) (_lt : i < a.count)
    (next : ∀ t, Ready e a 3 t → get t 9 = addr (i+1) → get t 0 = addr (atIndex a (i+1)) →
      ∀ w z, get t 14 = w → get t 15 = z → Runs e m a t (search m a (i+1) n w z) (scan e a (i+1) n))
    (s32 : State) (H32 : Ready e a 32 s32) (ix : get s32 9 = addr i) (row : get s32 0 = addr (atIndex a i))
    (acc upper : BitVec 64) (bits : get s32 14 = acc) (bitsHi : get s32 15 = upper)
    (hd : get s32 10 = diff m a i) (hs : get s32 11 = indexWord m a i >>> (6 : Nat))
    (hx : get s32 13 = indexWord m a i) :
    Runs e m a s32 (search m a (i+1) n acc (upper ||| bit m a i true))
      (quiet e 32 :: quiet e 33 :: quiet e 34 :: quiet e 35 ::
      quiet e 36 :: quiet e 37 :: quiet e 38 :: quiet e 39 ::
      quiet e 40 :: quiet e 41 :: scan e a (i+1) n) := by
  let s33 := (put s32 12 (1)).advancePC
  have eval32 : e.prog.evalInst (movZ 12 1) s32 = s33 := by
    exact movZStep _ _ 12 1
  obtain ⟨step32,H33⟩ := logicalStep ha (s := s32) H32 12 (1)
    (by decide) (by decide) (movZ 12 1) rfl eval32 (Event.mk.injEq .. |>.mpr ⟨H32.pc,H32.sp,rfl,rfl⟩) rfl rfl
  let s34 := (put s33 11 ((indexWord m a i >>> (6 : Nat)) ^^^ 1#64)).advancePC
  have eval33 : e.prog.evalInst (stateDiff) s33 = s34 := by
    rw [stateDiffStep]
    simp (config := {decide := true}) only [s33, getPc, getPS, getNext, getPutSame, getPutOther, s34, hs]
    <;> rfl
  obtain ⟨step33,H34⟩ := logicalStep ha (s := s33) H33 11 ((indexWord m a i >>> (6 : Nat)) ^^^ 1#64)
    (by decide) (by decide) (stateDiff) rfl eval33 (Event.mk.injEq .. |>.mpr ⟨H33.pc,H33.sp,rfl,rfl⟩) rfl rfl
  let s35 := (put s34 10 (mismatch m a i true)).advancePC
  have eval34 : e.prog.evalInst (combine) s34 = s35 := by
    rw [combineStep]
    simp (config := {decide := true}) only [s34, s33, getPc, getPS, getNext, getPutSame, getPutOther, s35, hd]
    <;> rfl
  obtain ⟨step34,H35⟩ := logicalStep ha (s := s34) H34 10 (mismatch m a i true)
    (by decide) (by decide) (combine) rfl eval34 (Event.mk.injEq .. |>.mpr ⟨H34.pc,H34.sp,rfl,rfl⟩) rfl rfl
  let s36 := (s35.setPState (AddWithCarry64 (mismatch m a i true) (~~~0#64) true).2).advancePC
  have cmp35 : e.prog.evalInst (regOp .SUBS .xzr (r 10) .xzr) s35 = s36 := by
    rw [compareZero]
    simp (config := {decide := true}) only [s35, s34, s33, getPc, getPS, getNext, getPutSame, getPutOther, s36]
    <;> rfl
  have step35 : Fragment e s35 s36 (quiet e 35) :=
    one (s := s35) (i := ⟨35,by decide⟩) ha.1 (H35.mem.symm ▸ ha.2.loaded) H35.running H35.pc
      rfl rfl cmp35 (Event.mk.injEq .. |>.mpr ⟨H35.pc,H35.sp,rfl,rfl⟩)
  have H36 : Ready e a 36 s36 :=
    ⟨advancePcAt (s := s35.setPState _) H35.pc,H35.running,H35.mem,H35.sp,H35.fp,
      H35.root,H35.right,H35.out,H35.saved⟩
  let s37 := (put s36 11 (if mismatch m a i true = 0#64 then 1#64 else 0#64)).advancePC
  have eval36 : e.prog.evalInst (setEq 11) s36 = s37 := by
    exact setEqStep _ _ _ (mismatch m a i true) 0 rfl
  obtain ⟨step36,H37⟩ := logicalStep ha (s := s36) H36 11 (if mismatch m a i true = 0#64 then 1#64 else 0#64)
    (by decide) (by decide) (setEq 11) rfl eval36 (Event.mk.injEq .. |>.mpr ⟨H36.pc,H36.sp,rfl,rfl⟩) rfl rfl
  let s38 := (put s37 11 (bit m a i true)).advancePC
  have eval37 : e.prog.evalInst (shl 11) s37 = s38 := by
    rw [shlStep]
    simp (config := {decide := true}) only [s37, s36, s35, s34, s33, getPc, getPS, getNext, getPutSame, getPutOther, s38, hx]
    <;> rfl
  obtain ⟨step37,H38⟩ := logicalStep ha (s := s37) H37 11 (bit m a i true)
    (by decide) (by decide) (shl 11) rfl eval37 (Event.mk.injEq .. |>.mpr ⟨H37.pc,H37.sp,rfl,rfl⟩) rfl rfl
  let s39 := (put s38 15 (upper ||| bit m a i true)).advancePC
  have eval38 : e.prog.evalInst (logic38) s38 = s39 := by
    rw [logic38Step]
    simp (config := {decide := true}) only [s38, s37, s36, s35, s34, s33, getPc, getPS, getNext, getPutSame, getPutOther, s39, bitsHi]
    <;> rfl
  obtain ⟨step38,H39⟩ := logicalStep ha (s := s38) H38 15 (upper ||| bit m a i true)
    (by decide) (by decide) (logic38) rfl eval38 (Event.mk.injEq .. |>.mpr ⟨H38.pc,H38.sp,rfl,rfl⟩) rfl rfl
  let s40 := (put s39 0 (addr (atIndex a (i+1)))).advancePC
  have eval39 : e.prog.evalInst (immOp .ADD 0 0 72) s39 = s40 := by
    rw [moveRow]
    simp (config := {decide := true}) only [s39, s38, s37, s36, s35, s34, s33, getPc, getPS, getNext, getPutSame, getPutOther, s40, row, ← nextIndex, Args.stride, ← BitVec.ofNat_add]
    <;> rfl
  obtain ⟨step39,H40⟩ := logicalStep ha (s := s39) H39 0 (addr (atIndex a (i+1)))
    (by decide) (by decide) (immOp .ADD 0 0 72) rfl eval39 (Event.mk.injEq .. |>.mpr ⟨H39.pc,H39.sp,rfl,rfl⟩) rfl rfl
  let s41 := (put s40 9 (addr (i+1))).advancePC
  have eval40 : e.prog.evalInst (immOp .ADD 9 9 1) s40 = s41 := by
    rw [bump]
    simp (config := {decide := true}) only [s40, s39, s38, s37, s36, s35, s34, s33, getPc, getPS, getNext, getPutSame, getPutOther, s41, ix, show addr i + 1 = addr (i+1) from (BitVec.ofNat_add ..).symm]
    <;> rfl
  obtain ⟨step40,H41⟩ := logicalStep ha (s := s40) H40 9 (addr (i+1))
    (by decide) (by decide) (immOp .ADD 9 9 1) rfl eval40 (Event.mk.injEq .. |>.mpr ⟨H40.pc,H40.sp,rfl,rfl⟩) rfl rfl
  let s42 := s41.setPC (s41.pc + (-152))
  have step41 : Fragment e s41 s42 (quiet e 41) :=
    one (s := s41) (t := s42) (i := ⟨41,by decide⟩) ha.1 (H41.mem.symm ▸ ha.2.loaded)
      H41.running H41.pc rfl rfl rfl (Event.mk.injEq .. |>.mpr ⟨H41.pc,H41.sp,rfl,rfl⟩)
  have H42 : Ready e a 3 s42 :=
    back H41 (-152) (by decide)
  obtain ⟨f,walk,post⟩ := next s42 H42
    (by simp (config := {decide := true}) only [s42, s41, s40, s39, s38, s37, s36, s35, s34, s33, getPc, getPS, getNext, getPutSame, getPutOther, ix] <;> rfl)
    (by simp (config := {decide := true}) only [s42, s41, s40, s39, s38, s37, s36, s35, s34, s33, getPc, getPS, getNext, getPutSame, getPutOther, row] <;> rfl)
    acc (upper ||| bit m a i true)
    (by simp (config := {decide := true}) only [s42, s41, s40, s39, s38, s37, s36, s35, s34, s33, getPc, getPS, getNext, getPutSame, getPutOther, bits] <;> rfl)
    (by simp (config := {decide := true}) only [s42, s41, s40, s39, s38, s37, s36, s35, s34, s33, getPc, getPS, getNext, getPutSame, getPutOther] <;> rfl)
  exact ⟨f,step32 _ _ (step33 _ _ (step34 _ _ (step35 _ _ (step36 _ _ (step37 _ _ (step38 _ _ (step39 _ _ (step40 _ _ (step41 _ _ (walk)))))))))),post⟩

private theorem scan27 {e : Env} {m : Lantern.Reference.Memory} {a : Args}
    (he : Entry m a) (ha : admitted e m a) (i n : Nat) (lt : i < a.count)
    (next : ∀ t, Ready e a 3 t → get t 9 = addr (i+1) → get t 0 = addr (atIndex a (i+1)) →
      ∀ w z, get t 14 = w → get t 15 = z → Runs e m a t (search m a (i+1) n w z) (scan e a (i+1) n))
    (s27 : State) (H27 : Ready e a 27 s27) (ix : get s27 9 = addr i) (row : get s27 0 = addr (atIndex a i))
    (acc upper : BitVec 64) (bits : get s27 14 = acc) (bitsHi : get s27 15 = upper)
    (hd : get s27 10 = diff m a i) (hs : get s27 11 = indexWord m a i >>> (6 : Nat))
    (hx : get s27 13 = indexWord m a i) :
    Runs e m a s27 (search m a i (n+1) acc upper)
      (quiet e 27 :: quiet e 28 :: quiet e 29 :: quiet e 30 ::
      quiet e 31 :: quiet e 32 :: quiet e 33 :: quiet e 34 ::
      quiet e 35 :: quiet e 36 :: quiet e 37 :: quiet e 38 ::
      quiet e 39 :: quiet e 40 :: quiet e 41 :: scan e a (i+1) n) := by
  let s28 := (put s27 12 (mismatch m a i false)).advancePC
  have eval27 : e.prog.evalInst (logic27) s27 = s28 := by
    rw [logic27Step]
    simp (config := {decide := true}) only [getPc, getPS, getNext, getPutSame, getPutOther, s28, hd, hs, mismatch, show addr (part false) = 0#64 from rfl, BitVec.xor_zero]
    <;> rfl
  obtain ⟨step27,H28⟩ := logicalStep ha (s := s27) H27 12 (mismatch m a i false)
    (by decide) (by decide) (logic27) rfl eval27 (Event.mk.injEq .. |>.mpr ⟨H27.pc,H27.sp,rfl,rfl⟩) rfl rfl
  let s29 := (s28.setPState (AddWithCarry64 (mismatch m a i false) (~~~0#64) true).2).advancePC
  have cmp28 : e.prog.evalInst (regOp .SUBS .xzr (r 12) .xzr) s28 = s29 := by
    rw [compareLow]
    simp (config := {decide := true}) only [s28, getPc, getPS, getNext, getPutSame, getPutOther, s29]
    <;> rfl
  have step28 : Fragment e s28 s29 (quiet e 28) :=
    one (s := s28) (i := ⟨28,by decide⟩) ha.1 (H28.mem.symm ▸ ha.2.loaded) H28.running H28.pc
      rfl rfl cmp28 (Event.mk.injEq .. |>.mpr ⟨H28.pc,H28.sp,rfl,rfl⟩)
  have H29 : Ready e a 29 s29 :=
    ⟨advancePcAt (s := s28.setPState _) H28.pc,H28.running,H28.mem,H28.sp,H28.fp,
      H28.root,H28.right,H28.out,H28.saved⟩
  let s30 := (put s29 12 (if mismatch m a i false = 0#64 then 1#64 else 0#64)).advancePC
  have eval29 : e.prog.evalInst (setEq 12) s29 = s30 := by
    exact setEqStep _ _ _ (mismatch m a i false) 0 rfl
  obtain ⟨step29,H30⟩ := logicalStep ha (s := s29) H29 12 (if mismatch m a i false = 0#64 then 1#64 else 0#64)
    (by decide) (by decide) (setEq 12) rfl eval29 (Event.mk.injEq .. |>.mpr ⟨H29.pc,H29.sp,rfl,rfl⟩) rfl rfl
  let s31 := (put s30 12 (bit m a i false)).advancePC
  have eval30 : e.prog.evalInst (shl 12) s30 = s31 := by
    rw [shlStep]
    simp (config := {decide := true}) only [s30, s29, s28, getPc, getPS, getNext, getPutSame, getPutOther, s31, hx]
    <;> rfl
  obtain ⟨step30,H31⟩ := logicalStep ha (s := s30) H30 12 (bit m a i false)
    (by decide) (by decide) (shl 12) rfl eval30 (Event.mk.injEq .. |>.mpr ⟨H30.pc,H30.sp,rfl,rfl⟩) rfl rfl
  let s32 := (put s31 14 (acc ||| bit m a i false)).advancePC
  have eval31 : e.prog.evalInst (logic31) s31 = s32 := by
    rw [logic31Step]
    simp (config := {decide := true}) only [s31, s30, s29, s28, getPc, getPS, getNext, getPutSame, getPutOther, s32, bits]
    <;> rfl
  obtain ⟨step31,H32⟩ := logicalStep ha (s := s31) H31 14 (acc ||| bit m a i false)
    (by decide) (by decide) (logic31) rfl eval31 (Event.mk.injEq .. |>.mpr ⟨H31.pc,H31.sp,rfl,rfl⟩) rfl rfl
  obtain ⟨f,walk,post⟩ := scan32 he ha i n lt next s32 H32
    (by simp (config := {decide := true}) only [s32, s31, s30, s29, s28, getPc, getPS, getNext, getPutSame, getPutOther, ix] <;> rfl)
    (by simp (config := {decide := true}) only [s32, s31, s30, s29, s28, getPc, getPS, getNext, getPutSame, getPutOther, row] <;> rfl)
    (acc ||| bit m a i false) upper
    (by simp (config := {decide := true}) only [s32, s31, s30, s29, s28, getPc, getPS, getNext, getPutSame, getPutOther, bits] <;> rfl)
    (by simp (config := {decide := true}) only [s32, s31, s30, s29, s28, getPc, getPS, getNext, getPutSame, getPutOther, bitsHi] <;> rfl)
    (by simp (config := {decide := true}) only [s32, s31, s30, s29, s28, getPc, getPS, getNext, getPutSame, getPutOther, hd] <;> rfl)
    (by simp (config := {decide := true}) only [s32, s31, s30, s29, s28, getPc, getPS, getNext, getPutSame, getPutOther, hs] <;> rfl)
    (by simp (config := {decide := true}) only [s32, s31, s30, s29, s28, getPc, getPS, getNext, getPutSame, getPutOther, hx] <;> rfl)
  exact ⟨f,step27 _ _ (step28 _ _ (step29 _ _ (step30 _ _ (step31 _ _ (walk))))),post⟩

private theorem scan21 {e : Env} {m : Lantern.Reference.Memory} {a : Args}
    (he : Entry m a) (ha : admitted e m a) (i n : Nat) (lt : i < a.count)
    (next : ∀ t, Ready e a 3 t → get t 9 = addr (i+1) → get t 0 = addr (atIndex a (i+1)) →
      ∀ w z, get t 14 = w → get t 15 = z → Runs e m a t (search m a (i+1) n w z) (scan e a (i+1) n))
    (s21 : State) (H21 : Ready e a 21 s21) (ix : get s21 9 = addr i) (row : get s21 0 = addr (atIndex a i))
    (acc upper : BitVec 64) (bits : get s21 14 = acc) (bitsHi : get s21 15 = upper)
    (diff : get s21 10 = rootDiff m (atIndex a i) a.root) :
    Runs e m a s21 (search m a i (n+1) acc upper)
      (readLog e 21 (atIndex a i+56) :: quiet e 22 :: quiet e 23 ::
      quiet e 24 :: readLog e 25 (atIndex a i+32) :: quiet e 26 ::
      quiet e 27 :: quiet e 28 :: quiet e 29 :: quiet e 30 ::
      quiet e 31 :: quiet e 32 :: quiet e 33 :: quiet e 34 ::
      quiet e 35 :: quiet e 36 :: quiet e 37 :: quiet e 38 ::
      quiet e 39 :: quiet e 40 :: quiet e 41 :: scan e a (i+1) n) := by
  let s22 := (put s21 11 (addr (u64At m (atIndex a i+56)))).advancePC
  obtain ⟨step21,H22⟩ := readStep ha (s := s21) H21 11 0 56 (atIndex a i+56)
    (by decide) (by decide) rfl (by simp (config := {decide := true}) only [getPc, getPS, getNext, getPutSame, getPutOther, row, ← BitVec.ofNat_add]) (by
      intro j hj
      rw [atIndex,Nat.add_assoc]
      exact Or.inl (addr_within_sub he.tableFit
        (show i*a.stride+56+8 ≤ a.count*a.stride by unfold Args.stride;omega) hj))
  let s23 := (put s22 12 (2)).advancePC
  have eval22 : e.prog.evalInst (movZ 12 2) s22 = s23 := by
    exact movZStep _ _ 12 2
  obtain ⟨step22,H23⟩ := logicalStep ha (s := s22) H22 12 (2)
    (by decide) (by decide) (movZ 12 2) rfl eval22 (Event.mk.injEq .. |>.mpr ⟨H22.pc,H22.sp,rfl,rfl⟩) rfl rfl
  let s24 := (put s23 11 ((addr (u64At m (atIndex a i + 56)) ^^^ 2#64))).advancePC
  have eval23 : e.prog.evalInst (stateDiff) s23 = s24 := by
    rw [stateDiffStep]
    simp (config := {decide := true}) only [s23, s22, getPc, getPS, getNext, getPutSame, getPutOther, s24]
    <;> rfl
  obtain ⟨step23,H24⟩ := logicalStep ha (s := s23) H23 11 ((addr (u64At m (atIndex a i + 56)) ^^^ 2#64))
    (by decide) (by decide) (stateDiff) rfl eval23 (Event.mk.injEq .. |>.mpr ⟨H23.pc,H23.sp,rfl,rfl⟩) rfl rfl
  let s25 := (put s24 10 (rootDiff m (atIndex a i) a.root ||| (addr (u64At m (atIndex a i + 56)) ^^^ 2#64))).advancePC
  have eval24 : e.prog.evalInst (combine) s24 = s25 := by
    rw [combineStep]
    simp (config := {decide := true}) only [s24, s23, s22, getPc, getPS, getNext, getPutSame, getPutOther, s25, diff]
    <;> rfl
  obtain ⟨step24,H25⟩ := logicalStep ha (s := s24) H24 10 (rootDiff m (atIndex a i) a.root ||| (addr (u64At m (atIndex a i + 56)) ^^^ 2#64))
    (by decide) (by decide) (combine) rfl eval24 (Event.mk.injEq .. |>.mpr ⟨H24.pc,H24.sp,rfl,rfl⟩) rfl rfl
  let s26 := (put s25 13 (addr (u64At m (atIndex a i+32)))).advancePC
  obtain ⟨step25,H26⟩ := readStep ha (s := s25) H25 13 0 32 (atIndex a i+32)
    (by decide) (by decide) rfl (by simp (config := {decide := true}) only [s25, s24, s23, s22, getPc, getPS, getNext, getPutSame, getPutOther, row, ← BitVec.ofNat_add]) (by
      intro j hj
      rw [atIndex,Nat.add_assoc]
      exact Or.inl (addr_within_sub he.tableFit
        (show i*a.stride+32+8 ≤ a.count*a.stride by unfold Args.stride;omega) hj))
  let s27 := (put s26 11 (indexWord m a i >>> (6 : Nat))).advancePC
  have eval26 : e.prog.evalInst (lsr 11 13 6) s26 = s27 := by
    rw [lsrStep _ _ _ _ _ (by decide)]
    simp (config := {decide := true}) only [s26, s25, s24, s23, s22, getPc, getPS, getNext, getPutSame, getPutOther, s27]
    <;> rfl
  obtain ⟨step26,H27⟩ := logicalStep ha (s := s26) H26 11 (indexWord m a i >>> (6 : Nat))
    (by decide) (by decide) (lsr 11 13 6) rfl eval26 (Event.mk.injEq .. |>.mpr ⟨H26.pc,H26.sp,rfl,rfl⟩) rfl rfl
  obtain ⟨f,walk,post⟩ := scan27 he ha i n lt next s27 H27
    (by simp (config := {decide := true}) only [s27, s26, s25, s24, s23, s22, getPc, getPS, getNext, getPutSame, getPutOther, ix] <;> rfl)
    (by simp (config := {decide := true}) only [s27, s26, s25, s24, s23, s22, getPc, getPS, getNext, getPutSame, getPutOther, row] <;> rfl)
    acc upper
    (by simp (config := {decide := true}) only [s27, s26, s25, s24, s23, s22, getPc, getPS, getNext, getPutSame, getPutOther, bits] <;> rfl)
    (by simp (config := {decide := true}) only [s27, s26, s25, s24, s23, s22, getPc, getPS, getNext, getPutSame, getPutOther, bitsHi] <;> rfl)
    (by simp (config := {decide := true}) only [s27, s26, s25, s24, s23, s22, getPc, getPS, getNext, getPutSame, getPutOther, diff] <;> rfl)
    (by simp (config := {decide := true}) only [s27, s26, s25, s24, s23, s22, getPc, getPS, getNext, getPutSame, getPutOther, diff] <;> rfl)
    (by simp (config := {decide := true}) only [s27, s26, s25, s24, s23, s22, getPc, getPS, getNext, getPutSame, getPutOther, diff] <;> rfl)
  exact ⟨f,step21 _ _ (step22 _ _ (step23 _ _ (step24 _ _ (step25 _ _ (step26 _ _ (walk)))))),post⟩

private theorem scan13 {e : Env} {m : Lantern.Reference.Memory} {a : Args}
    (he : Entry m a) (ha : admitted e m a) (i n : Nat) (lt : i < a.count)
    (next : ∀ t, Ready e a 3 t → get t 9 = addr (i+1) → get t 0 = addr (atIndex a (i+1)) →
      ∀ w z, get t 14 = w → get t 15 = z → Runs e m a t (search m a (i+1) n w z) (scan e a (i+1) n))
    (s13 : State) (H13 : Ready e a 13 s13) (ix : get s13 9 = addr i) (row : get s13 0 = addr (atIndex a i))
    (acc upper : BitVec 64) (bits : get s13 14 = acc) (bitsHi : get s13 15 = upper)
    (diff : get s13 10 = (lane m (atIndex a i) a.root ||| lane m (atIndex a i+8) (a.root+8))) :
    Runs e m a s13 (search m a i (n+1) acc upper)
      (readLog e 13 (atIndex a i+16) :: readLog e 14 (a.root+16) :: quiet e 15 ::
      quiet e 16 :: readLog e 17 (atIndex a i+24) :: readLog e 18 (a.root+24) ::
      quiet e 19 :: quiet e 20 :: readLog e 21 (atIndex a i+56) ::
      quiet e 22 :: quiet e 23 :: quiet e 24 ::
      readLog e 25 (atIndex a i+32) :: quiet e 26 :: quiet e 27 :: quiet e 28 :: quiet e 29 :: quiet e 30 ::
      quiet e 31 :: quiet e 32 :: quiet e 33 :: quiet e 34 ::
      quiet e 35 :: quiet e 36 :: quiet e 37 :: quiet e 38 ::
      quiet e 39 :: quiet e 40 :: quiet e 41 :: scan e a (i+1) n) := by
  let s14 := (put s13 11 (addr (u64At m (atIndex a i+16)))).advancePC
  obtain ⟨step13,H14⟩ := readStep ha (s := s13) H13 11 0 16 (atIndex a i+16)
    (by decide) (by decide) rfl (by simp (config := {decide := true}) only [getPc, getPS, getNext, getPutSame, getPutOther, row, ← BitVec.ofNat_add]) (by
      intro j hj
      rw [atIndex,Nat.add_assoc]
      exact Or.inl (addr_within_sub he.tableFit
        (show i*a.stride+16+8 ≤ a.count*a.stride by unfold Args.stride;omega) hj))
  let s15 := (put s14 12 (addr (u64At m (a.root+16)))).advancePC
  obtain ⟨step14,H15⟩ := readStep ha (s := s14) H14 12 1 16 (a.root+16)
    (by decide) (by decide) rfl (by rw [H14.root,← BitVec.ofNat_add]) (fun _ hj => Or.inr (Or.inr (addr_within_sub he.rootFit (by decide : 16+8 ≤ 32) hj)))
  let s16 := (put s15 11 (lane m (atIndex a i + 16) (a.root + 16))).advancePC
  have eval15 : e.prog.evalInst (stateDiff) s15 = s16 := by
    rw [stateDiffStep]
    simp (config := {decide := true}) only [s15, s14, getPc, getPS, getNext, getPutSame, getPutOther, s16]
    <;> rfl
  obtain ⟨step15,H16⟩ := logicalStep ha (s := s15) H15 11 (lane m (atIndex a i + 16) (a.root + 16))
    (by decide) (by decide) (stateDiff) rfl eval15 (Event.mk.injEq .. |>.mpr ⟨H15.pc,H15.sp,rfl,rfl⟩) rfl rfl
  let s17 := (put s16 10 (((lane m (atIndex a i) a.root ||| lane m (atIndex a i+8) (a.root+8)) ||| lane m (atIndex a i+16) (a.root+16)))).advancePC
  have eval16 : e.prog.evalInst (combine) s16 = s17 := by
    rw [combineStep]
    simp (config := {decide := true}) only [s16, s15, s14, getPc, getPS, getNext, getPutSame, getPutOther, s17, diff]
    <;> rfl
  obtain ⟨step16,H17⟩ := logicalStep ha (s := s16) H16 10 (((lane m (atIndex a i) a.root ||| lane m (atIndex a i+8) (a.root+8)) ||| lane m (atIndex a i+16) (a.root+16)))
    (by decide) (by decide) (combine) rfl eval16 (Event.mk.injEq .. |>.mpr ⟨H16.pc,H16.sp,rfl,rfl⟩) rfl rfl
  let s18 := (put s17 11 (addr (u64At m (atIndex a i+24)))).advancePC
  obtain ⟨step17,H18⟩ := readStep ha (s := s17) H17 11 0 24 (atIndex a i+24)
    (by decide) (by decide) rfl (by simp (config := {decide := true}) only [s17, s16, s15, s14, getPc, getPS, getNext, getPutSame, getPutOther, row, ← BitVec.ofNat_add]) (by
      intro j hj
      rw [atIndex,Nat.add_assoc]
      exact Or.inl (addr_within_sub he.tableFit
        (show i*a.stride+24+8 ≤ a.count*a.stride by unfold Args.stride;omega) hj))
  let s19 := (put s18 12 (addr (u64At m (a.root+24)))).advancePC
  obtain ⟨step18,H19⟩ := readStep ha (s := s18) H18 12 1 24 (a.root+24)
    (by decide) (by decide) rfl (by rw [H18.root,← BitVec.ofNat_add]) (fun _ hj => Or.inr (Or.inr (addr_within_sub he.rootFit (by decide : 24+8 ≤ 32) hj)))
  let s20 := (put s19 11 (lane m (atIndex a i + 24) (a.root + 24))).advancePC
  have eval19 : e.prog.evalInst (stateDiff) s19 = s20 := by
    rw [stateDiffStep]
    simp (config := {decide := true}) only [s19, s18, s17, s16, s15, s14, getPc, getPS, getNext, getPutSame, getPutOther, s20]
    <;> rfl
  obtain ⟨step19,H20⟩ := logicalStep ha (s := s19) H19 11 (lane m (atIndex a i + 24) (a.root + 24))
    (by decide) (by decide) (stateDiff) rfl eval19 (Event.mk.injEq .. |>.mpr ⟨H19.pc,H19.sp,rfl,rfl⟩) rfl rfl
  let s21 := (put s20 10 ((((lane m (atIndex a i) a.root ||| lane m (atIndex a i+8) (a.root+8)) ||| lane m (atIndex a i+16) (a.root+16)) ||| lane m (atIndex a i+24) (a.root+24)))).advancePC
  have eval20 : e.prog.evalInst (combine) s20 = s21 := by
    rw [combineStep]
    simp (config := {decide := true}) only [s20, s19, s18, s17, s16, s15, s14, getPc, getPS, getNext, getPutSame, getPutOther, s21]
    <;> rfl
  obtain ⟨step20,H21⟩ := logicalStep ha (s := s20) H20 10 ((((lane m (atIndex a i) a.root ||| lane m (atIndex a i+8) (a.root+8)) ||| lane m (atIndex a i+16) (a.root+16)) ||| lane m (atIndex a i+24) (a.root+24)))
    (by decide) (by decide) (combine) rfl eval20 (Event.mk.injEq .. |>.mpr ⟨H20.pc,H20.sp,rfl,rfl⟩) rfl rfl
  obtain ⟨f,walk,post⟩ := scan21 he ha i n lt next s21 H21
    (by simp (config := {decide := true}) only [s21, s20, s19, s18, s17, s16, s15, s14, getPc, getPS, getNext, getPutSame, getPutOther, ix])
    (by simp (config := {decide := true}) only [s21, s20, s19, s18, s17, s16, s15, s14, getPc, getPS, getNext, getPutSame, getPutOther, row])
    acc upper (by simp (config := {decide := true}) only [s21, s20, s19, s18, s17, s16, s15, s14, getPc, getPS, getNext, getPutSame, getPutOther, bits])
    (by simp (config := {decide := true}) only [s21, s20, s19, s18, s17, s16, s15, s14, getPc, getPS, getNext, getPutSame, getPutOther, bitsHi])
    (by simp (config := {decide := true}) only [s21, getPc, getPS, getNext, getPutSame, getPutOther] <;> rfl)
  exact ⟨f,step13 _ _ (step14 _ _ (step15 _ _ (step16 _ _ (step17 _ _ (step18 _ _ (step19 _ _ (step20 _ _ (walk)))))))),post⟩

private theorem scan6 {e : Env} {m : Lantern.Reference.Memory} {a : Args}
    (he : Entry m a) (ha : admitted e m a) (i n : Nat) (lt : i < a.count)
    (next : ∀ t, Ready e a 3 t → get t 9 = addr (i+1) → get t 0 = addr (atIndex a (i+1)) →
      ∀ w z, get t 14 = w → get t 15 = z → Runs e m a t (search m a (i+1) n w z) (scan e a (i+1) n))
    (s6 : State) (H6 : Ready e a 6 s6) (ix : get s6 9 = addr i) (row : get s6 0 = addr (atIndex a i))
    (acc upper : BitVec 64) (bits : get s6 14 = acc) (bitsHi : get s6 15 = upper) :
    Runs e m a s6 (search m a i (n+1) acc upper)
      (readLog e 6 (atIndex a i+0) :: readLog e 7 (a.root+0) :: quiet e 8 ::
      readLog e 9 (atIndex a i+8) :: readLog e 10 (a.root+8) :: quiet e 11 ::
      quiet e 12 :: readLog e 13 (atIndex a i+16) :: readLog e 14 (a.root+16) ::
      quiet e 15 :: quiet e 16 :: readLog e 17 (atIndex a i+24) ::
      readLog e 18 (a.root+24) :: quiet e 19 :: quiet e 20 ::
      readLog e 21 (atIndex a i+56) :: quiet e 22 :: quiet e 23 ::
      quiet e 24 :: readLog e 25 (atIndex a i+32) :: quiet e 26 ::
      quiet e 27 :: quiet e 28 :: quiet e 29 :: quiet e 30 ::
      quiet e 31 :: quiet e 32 :: quiet e 33 :: quiet e 34 ::
      quiet e 35 :: quiet e 36 :: quiet e 37 :: quiet e 38 ::
      quiet e 39 :: quiet e 40 :: quiet e 41 :: scan e a (i+1) n) := by
  let s7 := (put s6 10 (addr (u64At m (atIndex a i+0)))).advancePC
  obtain ⟨step6,H7⟩ := readStep ha (s := s6) H6 10 0 0 (atIndex a i+0)
    (by decide) (by decide) rfl (by simp (config := {decide := true}) only [getPc, getPS, getNext, getPutSame, getPutOther, row, ← BitVec.ofNat_add]) (by
      intro j hj
      rw [atIndex,Nat.add_assoc]
      exact Or.inl (addr_within_sub he.tableFit
        (show i*a.stride+0+8 ≤ a.count*a.stride by unfold Args.stride;omega) hj))
  let s8 := (put s7 11 (addr (u64At m (a.root+0)))).advancePC
  obtain ⟨step7,H8⟩ := readStep ha (s := s7) H7 11 1 0 (a.root+0)
    (by decide) (by decide) rfl (by rw [H7.root,← BitVec.ofNat_add]) (fun _ hj => Or.inr (Or.inr (addr_within_sub he.rootFit (by decide : 0+8 ≤ 32) hj)))
  let s9 := (put s8 10 (lane m (atIndex a i) a.root)).advancePC
  have eval8 : e.prog.evalInst (tagDiff) s8 = s9 := by
    rw [tagDiffStep]
    simp (config := {decide := true}) only [s8, s7, getPc, getPS, getNext, getPutSame, getPutOther, s9]
    <;> rfl
  obtain ⟨step8,H9⟩ := logicalStep ha (s := s8) H8 10 (lane m (atIndex a i) a.root)
    (by decide) (by decide) (tagDiff) rfl eval8 (Event.mk.injEq .. |>.mpr ⟨H8.pc,H8.sp,rfl,rfl⟩) rfl rfl
  let s10 := (put s9 11 (addr (u64At m (atIndex a i+8)))).advancePC
  obtain ⟨step9,H10⟩ := readStep ha (s := s9) H9 11 0 8 (atIndex a i+8)
    (by decide) (by decide) rfl (by simp (config := {decide := true}) only [s9, s8, s7, getPc, getPS, getNext, getPutSame, getPutOther, row, ← BitVec.ofNat_add]) (by
      intro j hj
      rw [atIndex,Nat.add_assoc]
      exact Or.inl (addr_within_sub he.tableFit
        (show i*a.stride+8+8 ≤ a.count*a.stride by unfold Args.stride;omega) hj))
  let s11 := (put s10 12 (addr (u64At m (a.root+8)))).advancePC
  obtain ⟨step10,H11⟩ := readStep ha (s := s10) H10 12 1 8 (a.root+8)
    (by decide) (by decide) rfl (by rw [H10.root,← BitVec.ofNat_add]) (fun _ hj => Or.inr (Or.inr (addr_within_sub he.rootFit (by decide : 8+8 ≤ 32) hj)))
  let s12 := (put s11 11 (lane m (atIndex a i + 8) (a.root + 8))).advancePC
  have eval11 : e.prog.evalInst (stateDiff) s11 = s12 := by
    rw [stateDiffStep]
    simp (config := {decide := true}) only [s11, s10, s9, s8, s7, getPc, getPS, getNext, getPutSame, getPutOther, s12]
    <;> rfl
  obtain ⟨step11,H12⟩ := logicalStep ha (s := s11) H11 11 (lane m (atIndex a i + 8) (a.root + 8))
    (by decide) (by decide) (stateDiff) rfl eval11 (Event.mk.injEq .. |>.mpr ⟨H11.pc,H11.sp,rfl,rfl⟩) rfl rfl
  let s13 := (put s12 10 ((lane m (atIndex a i) a.root ||| lane m (atIndex a i+8) (a.root+8)))).advancePC
  have eval12 : e.prog.evalInst (combine) s12 = s13 := by
    rw [combineStep]
    simp (config := {decide := true}) only [s12, s11, s10, s9, s8, s7, getPc, getPS, getNext, getPutSame, getPutOther, s13]
    <;> rfl
  obtain ⟨step12,H13⟩ := logicalStep ha (s := s12) H12 10 ((lane m (atIndex a i) a.root ||| lane m (atIndex a i+8) (a.root+8)))
    (by decide) (by decide) (combine) rfl eval12 (Event.mk.injEq .. |>.mpr ⟨H12.pc,H12.sp,rfl,rfl⟩) rfl rfl
  obtain ⟨f,walk,post⟩ := scan13 he ha i n lt next s13 H13
    (by simp (config := {decide := true}) only [s13, s12, s11, s10, s9, s8, s7, getPc, getPS, getNext, getPutSame, getPutOther, ix])
    (by simp (config := {decide := true}) only [s13, s12, s11, s10, s9, s8, s7, getPc, getPS, getNext, getPutSame, getPutOther, row])
    acc upper (by simp (config := {decide := true}) only [s13, s12, s11, s10, s9, s8, s7, getPc, getPS, getNext, getPutSame, getPutOther, bits])
    (by simp (config := {decide := true}) only [s13, s12, s11, s10, s9, s8, s7, getPc, getPS, getNext, getPutSame, getPutOther, bitsHi])
    (by simp (config := {decide := true}) only [s13, getPc, getPS, getNext, getPutSame, getPutOther] <;> rfl)
  exact ⟨f,step6 _ _ (step7 _ _ (step8 _ _ (step9 _ _ (step10 _ _ (step11 _ _ (step12 _ _ (walk))))))),post⟩

private theorem loop {e : Env} {m : Lantern.Reference.Memory} {a : Args}
    (he : Entry m a) (ha : admitted e m a) (n i : Nat) (total : i+n = a.count)
    (s : State) (h : Ready e a 3 s) (ix : get s 9 = addr i) (row : get s 0 = addr (atIndex a i))
    (acc upper : BitVec 64) (bits : get s 14 = acc) (bitsHi : get s 15 = upper) :
    Runs e m a s (search m a i n acc upper) (scan e a i n) := by
  induction n generalizing i s acc upper with
  | _ =>
    let x := addr i
    let y := addr (u64At m (a.query+8))
    let b := (put s 10 y).advancePC
    let t := (b.setPState (AddWithCarry64 x (~~~y) true).2).advancePC
    obtain ⟨first,B⟩ := readStep ha h 10 2 8 (a.query+8) (by decide) (by decide) rfl
      (by rw [h.right,← BitVec.ofNat_add]) (fun _ hj => Or.inr (Or.inl (addr_within_sub he.queryFit (by decide : 8+8 ≤ 200) hj)))
    have cmp : e.prog.evalInst (regOp .SUBS .xzr (r 9) (r 10)) b = t := by
      rw [cmpStep]
      simp (config := {decide := true}) only [t,b,getNext,getPutOther,getPutSame,ix,x]
    have pt : t.pc = pcAt e 5 := advancePcAt (s := b.setPState _) B.pc
    have loaded : e.prog.CodeLoaded s.mem := h.mem.symm ▸ ha.2.loaded
    have second : Fragment e b t (quiet e 4) :=
      one (s := b) (i := ⟨4,by decide⟩) ha.1 loaded h.running B.pc rfl rfl cmp
        (Event.mk.injEq .. |>.mpr ⟨B.pc,h.sp,rfl,rfl⟩)
    have third : Fragment e t (e.prog.evalInst (.bCond .CS 148) t) (quiet e 5) :=
      one (s := t) (i := ⟨5,by decide⟩) ha.1 loaded h.running pt rfl rfl rfl
        (Event.mk.injEq .. |>.mpr ⟨pt,h.sp,rfl,rfl⟩)
    have branch : e.prog.evalInst (.bCond .CS 148) t =
        if i < a.count then t.advancePC else t.setPC (t.pc+148) := by
      change (if (AddWithCarry64 x (~~~y) true).2.c then t.setPC (t.pc+148) else t.advancePC) = _
      have bound := countBound he
      have xx : x.toNat = i := Nat.mod_eq_of_lt (by omega)
      have yy : y.toNat = a.count := (NodeColumnsHeld.word _ _).trans he.countEq
      rw [subC]
      simp only [decide_eq_true_eq,xx,yy,← Nat.not_lt,ite_not]
    rw [branch] at third
    have keep9 : get t 9 = addr i := by simp (config := {decide := true}) only [t,b,getPS,getNext,getPutOther,ix]
    have keep0 : get t 0 = addr (atIndex a i) := by simp (config := {decide := true}) only [t,b,getPS,getNext,getPutOther,row]
    have keep14 : get t 14 = acc := by simp (config := {decide := true}) only [t,b,getPS,getNext,getPutOther,bits]
    have keep15 : get t 15 = upper := by simp (config := {decide := true}) only [t,b,getPS,getNext,getPutOther,bitsHi]
    rw [scan]
    first
    | (have no : ¬i < a.count := by omega
       rw [ite_eq_right no] at third
       have T : Ready e a 42 (t.setPC (t.pc+148)) :=
         ⟨pcForward pt 148 (by decide),h.running,h.mem,h.sp,h.fp,B.root,B.right,B.out,B.saved⟩
       obtain ⟨f,walk,post⟩ := conclude he ha _ T acc upper keep14 keep15
       exact ⟨f,first _ _ (second _ _ (third _ _ walk)),post⟩)
    | (rename_i k ih
       have lt : i < a.count := by omega
       rw [ite_eq_left lt] at third
       have T : Ready e a 6 t.advancePC :=
         ⟨advancePcAt pt,h.running,h.mem,h.sp,h.fp,B.root,B.right,B.out,B.saved⟩
       obtain ⟨f,walk,post⟩ := scan6 he ha i k lt (ih (i+1) (by omega)) _ T
         keep9 keep0 acc upper keep14 keep15
       exact ⟨f,first _ _ (second _ _ (third _ _ walk)),post⟩)

def footprint (e : Env) (_m : Lantern.Reference.Memory) (a : Args) :=
  quiet e 0 :: quiet e 1 :: quiet e 2 :: scan e a 0 a.count


theorem execution (e : Env) (m : Lantern.Reference.Memory) (a : Args)
    (he : Entry m a) (ha : admitted e m a) :
    Runs e m a e.state (ref m a) (footprint e m a) := by
  have H0 : Ready e a 0 e.state := by
    exact ⟨by simpa [pcAt,ha.1.offset] using ha.2.pc,ha.2.running,rfl,rfl,rfl,
      ha.2.argRegs 1 (by simp [argsList]),ha.2.argRegs 2 (by simp [argsList]),
      ha.2.argRegs 3 (by simp [argsList]),fun _ _ _ => rfl⟩
  let s0 := e.state
  let s1 := (put s0 9 (0)).advancePC
  have eval0 : e.prog.evalInst (movZ 9 0) s0 = s1 := by
    exact movZStep _ _ 9 0
  obtain ⟨step0,H1⟩ := logicalStep ha (s := s0) H0 9 (0)
    (by decide) (by decide) (movZ 9 0) rfl eval0 (Event.mk.injEq .. |>.mpr ⟨H0.pc,H0.sp,rfl,rfl⟩) rfl rfl
  let s2 := (put s1 14 (0)).advancePC
  have eval1 : e.prog.evalInst (movZ 14 0) s1 = s2 := by
    exact movZStep _ _ 14 0
  obtain ⟨step1,H2⟩ := logicalStep ha (s := s1) H1 14 (0)
    (by decide) (by decide) (movZ 14 0) rfl eval1 (Event.mk.injEq .. |>.mpr ⟨H1.pc,H1.sp,rfl,rfl⟩) rfl rfl
  let s3 := (put s2 15 (0)).advancePC
  have eval2 : e.prog.evalInst (movZ 15 0) s2 = s3 := by
    exact movZStep _ _ 15 0
  obtain ⟨step2,H3⟩ := logicalStep ha (s := s2) H2 15 (0)
    (by decide) (by decide) (movZ 15 0) rfl eval2 (Event.mk.injEq .. |>.mpr ⟨H2.pc,H2.sp,rfl,rfl⟩) rfl rfl
  obtain ⟨f,walk,post⟩ := loop he ha a.count 0 (Nat.zero_add _) s3 H3
    (by simp (config := {decide := true}) only [s3,s2,s1,getNext,getPutSame,getPutOther] <;> rfl)
    (by simp (config := {decide := true}) only [s3,s2,s1,getNext,getPutOther]; simp only [atIndex,Nat.zero_mul,Nat.add_zero]; exact ha.2.argRegs 0 (by simp [argsList]))
    0 0 (by simp (config := {decide := true}) only [s3,s2,getNext,getPutSame,getPutOther])
    (by simp (config := {decide := true}) only [s3,getNext,getPutSame])
  rw [ref_eq he]
  exact ⟨f,step0 _ _ (step1 _ _ (step2 _ _ (walk))),post⟩

private structure Safe (e : Env) (a : Args) (l : List Event) (fuel : Nat) : Prop where
  sp : ∀ ev ∈ l, ev.low = e.state.sp
  silent : calls e l = []
  accesses : ∀ x ∈ l.flatMap Event.accesses,
    (∃ d, d+8 ≤ 16 ∧ x = ⟨true, addr (a.out+d), 8⟩) ∨ (∃ d, d+8 ≤ a.count*a.stride ∧ x = ⟨false,addr (a.table+d),8⟩) ∨
      (∃ d, d+8 ≤ 200 ∧ x = ⟨false,addr (a.query+d),8⟩) ∨
      ∃ d, d+8 ≤ 32 ∧ x = ⟨false,addr (a.root+d),8⟩
  steps : l.length ≤ fuel

private theorem Safe.add {e : Env} {a : Args} {l : List Event} {fuel : Nat}
    (h : Safe e a l fuel) (i : Nat) (xs : List DataAccess)
    (ok : ∀ x ∈ xs, (∃ d, d+8 ≤ 16 ∧ x = ⟨true, addr (a.out+d), 8⟩) ∨ (∃ d, d+8 ≤ a.count*a.stride ∧ x = ⟨false,addr (a.table+d),8⟩) ∨
      (∃ d, d+8 ≤ 200 ∧ x = ⟨false,addr (a.query+d),8⟩) ∨
      ∃ d, d+8 ≤ 32 ∧ x = ⟨false,addr (a.root+d),8⟩) :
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
    (h : Safe e a l fuel) (i d : Nat) (ok : d+8 ≤ 200) :
    Safe e a (readLog e i (a.query+d) :: l) (fuel+1) :=
  h.add i _ (fun _ hx => Or.inr (Or.inr (Or.inl ⟨d,ok,List.mem_singleton.mp hx⟩)))

private theorem Safe.root {e : Env} {a : Args} {l : List Event} {fuel : Nat}
    (h : Safe e a l fuel) (i d : Nat) (ok : d+8 ≤ 32) :
    Safe e a (readLog e i (a.root+d) :: l) (fuel+1) :=
  h.add i _ (fun _ hx => Or.inr (Or.inr (Or.inr ⟨d,ok,List.mem_singleton.mp hx⟩)))

private theorem Safe.row {e : Env} {a : Args} {l : List Event} {fuel : Nat}
    (h : Safe e a l fuel) (i d : Nat) (ok : d+8 ≤ a.count*a.stride) :
    Safe e a (readLog e i (a.table+d) :: l) (fuel+1) :=
  h.add i _ (fun _ hx => Or.inr (Or.inl ⟨d,ok,List.mem_singleton.mp hx⟩))

private theorem safeFinish (e : Env) (a : Args) :
    Safe e a (finishLog e a) 4 := by
  have nil : Safe e a [] 0 := ⟨by simp,rfl,by simp,by simp⟩
  have tail := (nil.skip 52).skip 51
  have high := tail.add 50 [⟨true,addr (a.out+8),8⟩]
    (fun _ h => Or.inl ⟨8,by decide,List.mem_singleton.mp h⟩)
  exact high.add 49 [⟨true,addr a.out,8⟩] (fun _ h => Or.inl ⟨0,by decide,List.mem_singleton.mp h⟩)

private theorem safe (e : Env) (m : Lantern.Reference.Memory) (a : Args)
    (_he : Entry m a) (d k : Nat) (fit : d+k ≤ a.count) :
    Safe e a (scan e a d k) (39*k+14) := by
  induction k generalizing d with
  | zero =>
    rw [scan]
    exact ((((((((((safeFinish e a).skip 48).skip 47).skip 46).skip 45).skip 44).query 43 192 (by decide)).query 42 184 (by decide)).skip 5).skip 4).query 3 8 (by decide)
  | succ k ih =>
    have tail := ih (d+1) (by omega)
    rw [scan,show 39*(k+1)+14 = 39*k+14+39 by omega]
    simp only [atIndex,Nat.add_assoc]
    exact (((((((((((((((((((((((((((((((((((((((tail).skip 41).skip 40).skip 39).skip 38).skip 37).skip 36).skip 35).skip 34).skip 33).skip 32).skip 31).skip 30).skip 29).skip 28).skip 27).skip 26).row 25 (d*a.stride+32) (by unfold Args.stride;omega)).skip 24).skip 23).skip 22).row 21 (d*a.stride+56) (by unfold Args.stride;omega)).skip 20).skip 19).root 18 24 (by decide)).row 17 (d*a.stride+24) (by unfold Args.stride;omega)).skip 16).skip 15).root 14 16 (by decide)).row 13 (d*a.stride+16) (by unfold Args.stride;omega)).skip 12).skip 11).root 10 8 (by decide)).row 9 (d*a.stride+8) (by unfold Args.stride;omega)).skip 8).root 7 0 (by decide)).row 6 (d*a.stride+0) (by unfold Args.stride;omega)).skip 5).skip 4).query 3 8 (by decide)

private theorem safety (e : Env) (m : Lantern.Reference.Memory) (a : Args) (he : Entry m a) :
    Safe e a (footprint e m a) (stepBound m a) :=
  (((safe e m a he 0 a.count (by omega)).skip 2).skip 1).skip 0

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
  · exact Or.inl (addr_within_sub he.tableFit hd (List.mem_range.mp hj))
  · exact Or.inr (Or.inl (addr_within_sub he.queryFit hd (List.mem_range.mp hj)))
  · exact Or.inr (Or.inr (addr_within_sub he.rootFit hd (List.mem_range.mp hj)))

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
    (_he : Entry m₁ a) (hp : SamePublic e₁ e₂)
    (_hm : ∀ p, contract.readable m₁ a p → ¬contract.secret m₁ a p → m₁ p = m₂ p) :
    footprint e₁ m₁ a = footprint e₂ m₂ a := by
  have aux (k d : Nat) : scan e₁ a d k = scan e₂ a d k := by
    induction k generalizing d with
    | zero => simp only [scan,readLog,quiet,finishLog,writeLog,pcAt,hp.1,hp.2.2.2.2.2.1]
    | succ k ih => simp only [scan,readLog,quiet,pcAt,hp.1,hp.2.2.2.2.2.1,ih]
  simp only [footprint,aux,quiet,pcAt,hp.1,hp.2.2.2.2.2.1]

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

abbrev ControlTrace := Lantern.Reference.NodeColumnsHeld.ControlTrace machine controlExecution

theorem controlTrace : ControlTrace := by
  intro e₁ e₂ m₁ m₂ a f₁ f₂ pcs₁ pcs₂ he₁ he₂ ha₁ ha₂ hp hm ex₁ ex₂
  obtain ⟨_, hw₁, _⟩ := execution e₁ m₁ a he₁ ha₁
  obtain ⟨_, hw₂, _⟩ := execution e₂ m₂ a he₂ ha₂
  obtain ⟨t₁, hx₁, rfl⟩ := ex₁
  obtain ⟨t₂, hx₂, rfl⟩ := ex₂
  rw [(DWalk.unique hx₁ hw₁).2, (DWalk.unique hx₂ hw₂).2]
  exact congrArg (List.map Event.pc) (sameLog he₁ hp hm)

private def sampleArgs : Args := ⟨.mainnet, 0x2000038, 0x2020000, 0x2010000, 0x2100000, 0⟩
private def sampleBase : Lantern.Reference.Address := 0x37b040
private def sampleProg : Program := .ofWords sampleBase (words).toList
private def sampleData (_q : Lantern.Reference.Address) : BitVec 8 :=
  if _q.toNat = 0x2010000 then 1 else 0
private def sampleMem : Arm64.Memory := {
  cells := fun p => if sampleBase.toNat ≤ p.toNat ∧ p.toNat < sampleBase.toNat + 212 then
    some (some Perm.rx, (sampleProg).code[(p - sampleBase).toNat]!)
    else some (some Perm.rw, sampleData p)
}
private def sampleEnv : Env := {
  state := {
    pc := sampleBase
    sp := 0x3000000
    regs := (((RegFile.empty.write 0 (addr sampleArgs.table)).write 1 (addr sampleArgs.root)).write 2 (addr sampleArgs.query)).write 3 (addr sampleArgs.out)
    mem := (sampleMem)
    status := .Running
  }
  prog := (sampleProg)
  base := sampleBase
  textBytes := 212
  calleeName := fun _ => ""
  mkEvent := event
  stackBytes := 0
  entryOffset := 0
}

private theorem sampleLoaded : (sampleProg).CodeLoaded (sampleMem) := by
  unfold Program.CodeLoaded
  refine ⟨by decide, by decide, ?_⟩
  intro i hi
  change i < 212 at hi
  have hp : (sampleBase + addr i).toNat = 0x37b040 + i := by
    rw [BitVec.toNat_add, BitVec.toNat_ofNat, show sampleBase.toNat = 0x37b040 from rfl,
      Nat.mod_eq_of_lt (by omega : i < 2 ^ 64), Nat.mod_eq_of_lt (by omega)]
  have hi' : (sampleBase + addr i - sampleBase).toNat = i := by
    rw [show sampleBase + addr i - sampleBase = addr i by bv_omega]
    rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]
  have hc : (sampleMem).cells (sampleBase + addr i) = some (some Perm.rx, (sampleProg).code[i]) := by
    simp only [sampleMem, hp, show sampleBase.toNat = 0x37b040 from rfl, hi']
    rw [ite_eq_left (by omega : 0x37b040 ≤ 0x37b040 + i ∧ 0x37b040 + i < 0x37b040 + 212),
      getElem!_pos (sampleProg).code i hi]
  change (sampleMem).read8 (sampleBase + addr i) = _ ∧ (sampleMem).perm (sampleBase + addr i) = some Perm.rx ∧
    (sampleMem).isLazyFree (sampleBase + addr i) = false
  simp [Arm64.Memory.read8, Arm64.Memory.perm, Arm64.Memory.isLazyFree, hc] <;> exact ⟨rfl, rfl⟩

private theorem samplePerm (q : Lantern.Reference.Address) (hq : 0x37b040 + 212 ≤ q.toNat) :
    (sampleMem).canRead q 1 = true ∧ (sampleMem).canWrite q 1 = true := by
  have hc : (sampleMem).cells q = some (some Perm.rw, sampleData q) := by
    change (if 0x37b040 ≤ q.toNat ∧ q.toNat < 0x37b040 + 212 then _ else _) = _
    rw [ite_eq_right (by omega : ¬(0x37b040 ≤ q.toNat ∧ q.toNat < 0x37b040 + 212))]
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
      | 0 | 1 | 2 | 3 => rfl
      | _ + 4 => change _ < 4 at hi; omega
    · intro q hq
      change 0x3000000 - 0 ≤ q.toNat ∧ q.toNat < 0x3000000 at hq
      omega
    · intro q hq h
      change 0x2100000 ≤ q.toNat ∧ q.toNat < 0x2100000 + 16 at hq
      change 0x37b040 ≤ q.toNat ∧ q.toNat < 0x37b040 + 212 at h
      omega
    · intro q hq
      change 0x3000000 - 0 ≤ q.toNat ∧ q.toNat < 0x3000000 at hq
      omega
    · intro q hq
      change (0x2000038 ≤ q.toNat ∧ q.toNat < 0x2000038 + 0) ∨
        (0x2010000 ≤ q.toNat ∧ q.toNat < 0x2010000 + 200) ∨
        (0x2020000 ≤ q.toNat ∧ q.toNat < 0x2020000 + 32) at hq
      exact ((samplePerm) q (by omega)).1
    · intro q hq
      change 0x2100000 ≤ q.toNat ∧ q.toNat < 0x2100000 + 16 at hq
      exact (samplePerm) q (by omega)


end Lantern.ARM64.NodeColumnsHeld
