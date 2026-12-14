import LanternReference.NodeMaxBlobs
import LanternModels.ARM64.lantern_node_max_blobsImage
import LanternProofs.NodeForkLimit.Arithmetic
import LanternProofs.ARM64.lantern_app_store_slot.Loop

namespace Lantern.ARM64.lantern_node_max_blobs

open Arm64 Lantern.Contract Lantern.Models Lantern.Models.ARM64
open Lantern.Reference Lantern.Reference.NodeForkLimit
open Lantern.Proofs.ARM64.Contract Lantern.Proofs.ARM64.Helpers Lantern.Proofs.ARM64.Helpers.Mem
open Lantern.Proofs.ARM64.lantern_app_store_slot
  (r get put load movZ regOp retInst event loadStep movZStep immOp subResult cmpStep subC subZ retStep
    getPutSame getPutOther getNext getPc pcAt advancePcAt)

set_option linter.unusedSimpArgs false
set_option maxHeartbeats 1200000

abbrev stepBound (_ : Lantern.Reference.Memory) (_ : Args) : Nat := 15

private abbrev k := Kind.blobs

abbrev words := lantern_node_max_blobs.words0

private def subtract : Instr := immOp .SUB 9 9 88
private def shift : Instr := .bitfield .W64 .UBFM (r 9) (r 9) 3 63
private def publish : Instr := .str .X64 (r 9) (.Offset (r 1) 0)
private def choose (d l r' : Nat) : Instr :=
  .condSelect .W64 .CSEL (r d) (r l) (r r') .CS

def instrs : Array Instr :=
  #[load 9 0,
    subtract,
    shift,
    load 10 8,
    load 11 16,
    load 12 24,
    .addSubImm .W64 .SUBS .xzr (r 10) 5 false,
    choose 11 12 11,
    .bitfield .W64 .UBFM (r 10) (r 9) 7 63,
    .bitfield .W64 .UBFM (r 12) (r 11) 57 56,
    regOp .SUBS .xzr (r 10) (r 11),
    choose 9 12 9,
    publish,
    movZ 0 0,
    retInst]

theorem decoded (i : Fin 15) : decode (words)[i.val]! = some (instrs)[i.val]! := by decide +revert

def program (e : Env) : Program := .ofWords e.base (words).toList

structure Image (e : Env) : Prop where
  offset : e.entryOffset = 0
  size : e.textBytes = 60
  prog : e.prog = program e
  mkEvent : e.mkEvent = event

def admitted (e : Env) (m : Lantern.Reference.Memory) (a : Args) : Prop :=
  Image e ∧ Admissible (argsList a) 0 ((spec k).readable m a) ((spec k).writable m a) e m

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
    (placed : e.prog.CodeLoaded s.mem) {i : Fin 15} (pc : s.pc = pcAt e i.val) :
    e.prog.fetchMem s.mem s.pc = some (instrs)[i.val]! := by
  rw [h.prog] at placed ⊢
  rw [pc, pcAt, program, fetch_word_at _ _ _ placed ⟨i.val, i.isLt⟩]
  have ix : i.val < (words).size := i.isLt
  simpa only [getElem!_pos (words) i.val ix] using decoded i

private theorem shiftStep (p : Program) (s : State) :
    p.evalInst shift s = (put s 9 (get s 9 >>> (3 : Nat))).advancePC := rfl

private theorem subtractStep (p : Program) (s : State) :
    p.evalInst subtract s = (put s 9 (get s 9 - 88)).advancePC := by
  simp [Program.evalInst, execInstWithSvc, evalAddSub, State.writeReg, State.readReg, subtract]
  have h := subResult (get s 9) (88 : BitVec 64)
  change (AddWithCarry64 (get s 9) 18446744073709551527#64 true).1 = _ at h
  rw [h]
  rfl

private theorem compareFork (p : Program) (s : State) :
    p.evalInst (.addSubImm .W64 .SUBS .xzr (r 10) 5 false) s =
      (s.setPState (AddWithCarry64 (get s 10) (~~~(addr (cutoff k))) true).2).advancePC := by
  simp [Program.evalInst, execInstWithSvc, evalAddSub, State.writeReg, State.readReg, State.writeReg64]
  <;> rfl

private theorem condCS (x y : BitVec 64) :
    ConditionHolds .CS (AddWithCarry64 x (~~~y) true).2 = decide (y ≤ x) :=
  subC x y

private theorem selectStep (p : Program) (s : State) (d l j : Nat) :
    p.evalInst (choose d l j) s =
      (put s d (if ConditionHolds .CS s.pstate then get s l else get s j)).advancePC := by
  unfold Program.evalInst execInstWithSvc choose execCondSelect
  by_cases hc : ConditionHolds .CS s.pstate = true <;>
    simp [State.writeReg, State.readReg, hc] <;> rfl

private theorem unitsStep (p : Program) (s : State) :
    p.evalInst (.bitfield .W64 .UBFM (r 10) (r 9) 7 63) s =
      (put s 10 (get s 9 >>> (7 : Nat))).advancePC := rfl

private theorem productStep (p : Program) (s : State) :
    p.evalInst (.bitfield .W64 .UBFM (r 12) (r 11) 57 56) s =
      (put s 12 (get s 11 <<< (7 : Nat))).advancePC := by
  rfl

private theorem getPS (s : State) (p : PState) (i : Nat) : get (s.setPState p) i = get s i := rfl

private theorem storeStep (p : Program) (s : State)
    (hc : s.mem.canWrite (get s 1) 8 = true) :
    p.evalInst publish s = (s.setMem (s.mem.write64 (get s 1) (get s 9))).advancePC := by
  change s.mem.canWrite (s.readReg64 (.gpr 1#5)) 8 = true at hc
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
  have hsize : e.prog.code.length = 60 := by
    rw [h.prog, program, ofWords_code_length]
    decide
  have hbase : e.prog.base = e.base := by rw [h.prog, program]; rfl
  have hout : ¬Within out 8 (e.prog.base + addr i) := fun hw => by
    apply apart _ hw
    rw [hbase, hsize] at hfit
    have hi' : i < 60 := hsize ▸ hi
    unfold image Within
    rw [h.size, hbase, BitVec.toNat_add, BitVec.toNat_ofNat,
      Nat.mod_eq_of_lt (by omega : i < 2 ^ 64), Nat.mod_eq_of_lt (by omega)]
    omega
  refine ⟨?_, ?_, ?_⟩
  · rwa [read8_write64_outside _ out hf v _ hout]
  · rwa [perm_write64]
  · exact isLazyFree_write64_false _ _ _ _ hl

local instance : Inhabited Event := ⟨⟨0, 0, [], none⟩⟩

def footprint (e : Env) (a : Args) : List Event :=
  let rd := fun i p => Event.mk (pcAt e i) e.state.sp [⟨false, addr p, 8⟩] none
  let quiet := fun i => Event.mk (pcAt e i) e.state.sp [] none
  [rd 0 (a.view + 0), quiet 1, quiet 2, rd 3 (a.view + 8), rd 4 (a.view + 16), rd 5 (a.view + 24), quiet 6, quiet 7, quiet 8, quiet 9, quiet 10, quiet 11,
   ⟨pcAt e 12, e.state.sp, [⟨true, addr a.out, 8⟩], none⟩, quiet 13, quiet 14]

private theorem entryRead {e : Env} {m : Lantern.Reference.Memory} {a : Args}
    (ha : admitted e m a) (he : Entry k m a) {off : Nat} (hf : off + 8 ≤ (viewBytes k)) :
    e.state.mem.canRead (addr (a.view + off)) 8 = true :=
  canRead8_of_canRead1 _ _ (fun _ hj => ha.2.readPerm _ (addr_within_sub he.viewFit hf hj))

private theorem uintRead (e : Env) {m : Lantern.Reference.Memory} {a : Args}
    (ha : admitted e m a) (p : Nat) : e.state.mem.read64 (addr p) = addr (u64At m p) := by
  apply BitVec.eq_of_toNat_eq
  rw [read64_toNat_eq_u64At _ _ ha.2.memory, BitVec.toNat_ofNat,
    Nat.mod_eq_of_lt (SeenSize.u64At_lt m p)]


private abbrev Fragment (e : Env) (s t : State) (ev : Event) : Prop :=
  ∀ f events, DWalk e.prog e.mkEvent 0 t f events → DWalk e.prog e.mkEvent 0 s f (ev :: events)

private theorem one {e : Env} {s t : State} {ev : Event} {i : Fin 15}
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

theorem execution (e : Env) (m : Lantern.Reference.Memory) (a : Args)
    (he : Entry k m a) (ha : admitted e m a) :
    ∃ f, DWalk e.prog e.mkEvent 0 e.state f (footprint e a) ∧ (machine).returned e f ∧
      (spec k).result m a (get f 0).toNat f.mem.read8 ∧
      (∀ p, ¬(spec k).writable m a p → f.mem.read8 p = m p) := by
  have hi := ha.1
  have h := ha.2
  let s0 := e.state
  have fromArg : get s0 0 = addr a.view := h.argRegs 0 (by simp [argsList])
  have outArg : get s0 1 = addr a.out := h.argRegs 1 (by simp [argsList])
  let stride := addr (u64At m a.view)
  let fno := addr (u64At m (a.view + 8))
  let lo := addr (early k m a)
  let hiVal := addr (late k m a)
  let cap := if addr (cutoff k) ≤ fno then hiVal else lo
  let slots := (stride - 88) >>> (3 : Nat)
  let val := if cap ≤ test k slots then times k cap else slots
  let s1 := (put s0 9 stride).advancePC
  let s2 := (put s1 9 (stride - 88)).advancePC
  let s3 := (put s2 9 slots).advancePC
  let s4 := (put s3 10 fno).advancePC
  let s5 := (put s4 11 lo).advancePC
  let s6 := (put s5 12 hiVal).advancePC
  let s7 := (s6.setPState (AddWithCarry64 fno (~~~(addr (cutoff k))) true).2).advancePC
  let s8 := (put s7 11 cap).advancePC
  let s9 := (put s8 10 (test k slots)).advancePC
  let s10 := (put s9 12 (times k cap)).advancePC
  let s11 := (s10.setPState (AddWithCarry64 (test k slots) (~~~cap) true).2).advancePC
  let s12 := (put s11 9 val).advancePC
  let post := s0.mem.write64 (addr a.out) val
  let s13 := (s12.setMem post).advancePC
  let s14 := (put s13 0 0).advancePC
  let f := s14.setPC (ret e)
  have at0 : s0.pc = pcAt e 0 := by simpa only [s0, pcAt, hi.offset] using h.pc
  have at1 : s1.pc = pcAt e 1 := advancePcAt at0
  have at2 : s2.pc = pcAt e 2 := advancePcAt at1
  have at3 : s3.pc = pcAt e 3 := advancePcAt at2
  have at4 : s4.pc = pcAt e 4 := advancePcAt at3
  have at5 : s5.pc = pcAt e 5 := advancePcAt at4
  have at6 : s6.pc = pcAt e 6 := advancePcAt at5
  have at7 : s7.pc = pcAt e 7 := advancePcAt at6
  have at8 : s8.pc = pcAt e 8 := advancePcAt at7
  have at9 : s9.pc = pcAt e 9 := advancePcAt at8
  have at10 : s10.pc = pcAt e 10 := advancePcAt at9
  have at11 : s11.pc = pcAt e 11 := advancePcAt at10
  have at12 : s12.pc = pcAt e 12 := advancePcAt at11
  have at13 : s13.pc = pcAt e 13 := advancePcAt at12
  have at14 : s14.pc = pcAt e 14 := advancePcAt at13
  have in0 : get s0 0 + 0 = addr (a.view + 0) := by
    simp (config := {decide := true}) only [getNext, getPutOther, fromArg, addr, BitVec.ofNat_add]
    <;> rfl
  have got0 : e.prog.evalInst (instrs)[0]! s0 = s1 := by
    have perm : s0.mem.canRead (get s0 0 + 0) 8 = true := by
      rw [in0]
      exact entryRead ha he (off := 0) (by decide)
    rw [show (instrs)[0]! = load 9 0 from rfl, loadStep _ _ _ _ perm, in0,
      show s0.mem = e.state.mem from rfl, uintRead e ha]
    <;> rfl
  have got1 : e.prog.evalInst (instrs)[1]! s1 = s2 := by
    change e.prog.evalInst (subtract) s1 = _
    rw [subtractStep]
    simp (config := {decide := true}) only [s2, s1, getPS, getNext, getPutSame, getPutOther, slots, val, cap, test, times, k]
    <;> rfl
  have got2 : e.prog.evalInst (instrs)[2]! s2 = s3 := by
    change e.prog.evalInst (shift) s2 = _
    rw [shiftStep]
    simp (config := {decide := true}) only [s3, s2, s1, getPS, getNext, getPutSame, getPutOther, slots, val, cap, test, times, k]
    <;> rfl
  have in3 : get s3 0 + 8 = addr (a.view + 8) := by
    simp (config := {decide := true}) only [s3, s2, s1, getNext, getPutOther, fromArg, addr, BitVec.ofNat_add]
    <;> rfl
  have got3 : e.prog.evalInst (instrs)[3]! s3 = s4 := by
    have perm : s3.mem.canRead (get s3 0 + 8) 8 = true := by
      rw [in3]
      exact entryRead ha he (off := 8) (by decide)
    rw [show (instrs)[3]! = load 10 8 from rfl, loadStep _ _ _ _ perm, in3,
      show s3.mem = e.state.mem from rfl, uintRead e ha]
    <;> rfl
  have in4 : get s4 0 + 16 = addr (a.view + 16) := by
    simp (config := {decide := true}) only [s4, s3, s2, s1, getNext, getPutOther, fromArg, addr, BitVec.ofNat_add]
    <;> rfl
  have got4 : e.prog.evalInst (instrs)[4]! s4 = s5 := by
    have perm : s4.mem.canRead (get s4 0 + 16) 8 = true := by
      rw [in4]
      exact entryRead ha he (off := 16) (by decide)
    rw [show (instrs)[4]! = load 11 16 from rfl, loadStep _ _ _ _ perm, in4,
      show s4.mem = e.state.mem from rfl, uintRead e ha]
    <;> rfl
  have in5 : get s5 0 + 24 = addr (a.view + 24) := by
    simp (config := {decide := true}) only [s5, s4, s3, s2, s1, getNext, getPutOther, fromArg, addr, BitVec.ofNat_add]
    <;> rfl
  have got5 : e.prog.evalInst (instrs)[5]! s5 = s6 := by
    have perm : s5.mem.canRead (get s5 0 + 24) 8 = true := by
      rw [in5]
      exact entryRead ha he (off := 24) (by decide)
    rw [show (instrs)[5]! = load 12 24 from rfl, loadStep _ _ _ _ perm, in5,
      show s5.mem = e.state.mem from rfl, uintRead e ha]
    <;> rfl
  have got6 : e.prog.evalInst (instrs)[6]! s6 = s7 := by
    change e.prog.evalInst (.addSubImm .W64 .SUBS .xzr (r 10) 5 false) s6 = _
    rw [compareFork]
    simp (config := {decide := true}) only [s7, s6, s5, s4, s3, s2, s1, getPS, getNext, getPutSame, getPutOther, slots, val, cap, test, times, k]
    <;> rfl
  have got7 : e.prog.evalInst (instrs)[7]! s7 = s8 := by
    change e.prog.evalInst (choose 11 12 11) s7 = _
    have hc : ConditionHolds .CS s7.pstate = decide (addr (cutoff k) ≤ fno) := condCS (fno) (addr (cutoff k))
    rw [selectStep, hc]
    simp only [decide_eq_true_eq, cap]
    simp (config := {decide := true}) only [s8, s7, s6, s5, s4, s3, s2, s1, getPS, getNext, getPutSame, getPutOther, slots, val, cap, test, times, k]
    <;> rfl
  have got8 : e.prog.evalInst (instrs)[8]! s8 = s9 := by
    change e.prog.evalInst (.bitfield .W64 .UBFM (r 10) (r 9) 7 63) s8 = _
    rw [unitsStep]
    simp (config := {decide := true}) only [s9, s8, s7, s6, s5, s4, s3, s2, s1, getPS, getNext, getPutSame, getPutOther, slots, val, cap, test, times, k]
    <;> rfl
  have got9 : e.prog.evalInst (instrs)[9]! s9 = s10 := by
    change e.prog.evalInst (.bitfield .W64 .UBFM (r 12) (r 11) 57 56) s9 = _
    rw [productStep]
    simp (config := {decide := true}) only [s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, getPS, getNext, getPutSame, getPutOther, slots, val, cap, test, times, k]
    <;> rfl
  have got10 : e.prog.evalInst (instrs)[10]! s10 = s11 := by
    change e.prog.evalInst (regOp .SUBS .xzr (r 10) (r 11)) s10 = _
    rw [cmpStep]
    simp (config := {decide := true}) only [s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, getPS, getNext, getPutSame, getPutOther, slots, val, cap, test, times, k]
    <;> rfl
  have got11 : e.prog.evalInst (instrs)[11]! s11 = s12 := by
    change e.prog.evalInst (choose 9 12 9) s11 = _
    have hc : ConditionHolds .CS s11.pstate = decide (cap ≤ test k slots) := condCS (test k slots) (cap)
    rw [selectStep, hc]
    simp only [decide_eq_true_eq, val]
    simp (config := {decide := true}) only [s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, getPS, getNext, getPutSame, getPutOther, slots, val, cap, test, times, k]
    <;> rfl
  have out12 : get s12 1 = addr a.out := by
    simp (config := {decide := true}) only [s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, getNext, getPS, getPutOther, outArg]
  have got12 : e.prog.evalInst (instrs)[12]! s12 = s13 := by
    have perm : s12.mem.canWrite (get s12 1) 8 = true := by
      rw [out12]
      exact canWrite8_of_canWrite1 _ _ (fun _ hj => (h.writePerm _ (addr_within_sub he.outFits (by decide : 0 + 8 ≤ 8) hj)).2)
    change e.prog.evalInst publish s12 = _
    rw [storeStep _ _ perm, out12]
    simp (config := {decide := true}) only [s13, s12, getNext, getPutSame, post]
    rfl
  have got13 : e.prog.evalInst (instrs)[13]! s13 = s14 := movZStep e.prog s13 0 0
  have saved (i : Nat) (lo : 18 ≤ i) (up : i ≤ 30) : get s14 i = get e.state i := by
    have hn0 : BitVec.ofNat 5 i ≠ BitVec.ofNat 5 0 := by
      intro heq; have hx := congrArg BitVec.toNat heq
      rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega : i < 2 ^ 5)] at hx
      change i = 0 at hx; omega
    have hn9 : BitVec.ofNat 5 i ≠ BitVec.ofNat 5 9 := by
      intro heq; have hx := congrArg BitVec.toNat heq
      rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega : i < 2 ^ 5)] at hx
      change i = 9 at hx; omega
    have hn10 : BitVec.ofNat 5 i ≠ BitVec.ofNat 5 10 := by
      intro heq; have hx := congrArg BitVec.toNat heq
      rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega : i < 2 ^ 5)] at hx
      change i = 10 at hx; omega
    have hn11 : BitVec.ofNat 5 i ≠ BitVec.ofNat 5 11 := by
      intro heq; have hx := congrArg BitVec.toNat heq
      rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega : i < 2 ^ 5)] at hx
      change i = 11 at hx; omega
    have hn12 : BitVec.ofNat 5 i ≠ BitVec.ofNat 5 12 := by
      intro heq; have hx := congrArg BitVec.toNat heq
      rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega : i < 2 ^ 5)] at hx
      change i = 12 at hx; omega
    have getMem (s : State) (m : Arm64.Memory) (j : Nat) : get (s.setMem m) j = get s j := rfl
    simp only [s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, getNext, getPutOther _ _ _ _ hn0,
      getPutOther _ _ _ _ hn9, getPutOther _ _ _ _ hn10, getPutOther _ _ _ _ hn11, getPutOther _ _ _ _ hn12, getPS, getMem, s0]
  have got14 : e.prog.evalInst (instrs)[14]! s14 = f := by
    change e.prog.evalInst retInst s14 = _
    rw [retStep, saved 30 (by decide) (by decide)]
    rfl
  have hmem : e.prog.CodeLoaded post := codeAfterStore hi he.outFits val h.dataApart h.loaded
  have obs0 : event (instrs)[0]! s0 = (footprint e a)[0]! := by
    exact Event.mk.injEq .. |>.mpr ⟨at0, rfl, congrArg (fun p => [DataAccess.mk false p 8]) in0, rfl⟩
  have obs1 : event (instrs)[1]! s1 = (footprint e a)[1]! := by
    exact congrArg (fun p => Event.mk p e.state.sp [] none) at1
  have obs2 : event (instrs)[2]! s2 = (footprint e a)[2]! := by
    exact congrArg (fun p => Event.mk p e.state.sp [] none) at2
  have obs3 : event (instrs)[3]! s3 = (footprint e a)[3]! := by
    exact Event.mk.injEq .. |>.mpr ⟨at3, rfl, congrArg (fun p => [DataAccess.mk false p 8]) in3, rfl⟩
  have obs4 : event (instrs)[4]! s4 = (footprint e a)[4]! := by
    exact Event.mk.injEq .. |>.mpr ⟨at4, rfl, congrArg (fun p => [DataAccess.mk false p 8]) in4, rfl⟩
  have obs5 : event (instrs)[5]! s5 = (footprint e a)[5]! := by
    exact Event.mk.injEq .. |>.mpr ⟨at5, rfl, congrArg (fun p => [DataAccess.mk false p 8]) in5, rfl⟩
  have obs6 : event (instrs)[6]! s6 = (footprint e a)[6]! := by
    exact congrArg (fun p => Event.mk p e.state.sp [] none) at6
  have obs7 : event (instrs)[7]! s7 = (footprint e a)[7]! := by
    exact congrArg (fun p => Event.mk p e.state.sp [] none) at7
  have obs8 : event (instrs)[8]! s8 = (footprint e a)[8]! := by
    exact congrArg (fun p => Event.mk p e.state.sp [] none) at8
  have obs9 : event (instrs)[9]! s9 = (footprint e a)[9]! := by
    exact congrArg (fun p => Event.mk p e.state.sp [] none) at9
  have obs10 : event (instrs)[10]! s10 = (footprint e a)[10]! := by
    exact congrArg (fun p => Event.mk p e.state.sp [] none) at10
  have obs11 : event (instrs)[11]! s11 = (footprint e a)[11]! := by
    exact congrArg (fun p => Event.mk p e.state.sp [] none) at11
  have out12' : (evalAddrMode s12 (.Offset (r 1) 0)).1 = addr a.out := by
    change get s12 1 + 0 = addr a.out
    exact (BitVec.add_zero _).trans out12
  have obs12 : event (instrs)[12]! s12 = (footprint e a)[12]! := by
    exact Event.mk.injEq .. |>.mpr ⟨at12, rfl, congrArg (fun p => [DataAccess.mk true p 8]) out12', rfl⟩
  have obs13 : event (instrs)[13]! s13 = (footprint e a)[13]! := by
    exact congrArg (fun p => Event.mk p e.state.sp [] none) at13
  have obs14 : event (instrs)[14]! s14 = (footprint e a)[14]! := by
    exact congrArg (fun p => Event.mk p e.state.sp [] none) at14
  have w14 : DWalk e.prog e.mkEvent 0 s14 f [(footprint e a)[14]!] := by
    have one := DWalk.last (s := s14) (prog := e.prog) (mkEv := e.mkEvent) h.running
      (fetch (s := s14) (i := ⟨14, by decide⟩) hi hmem at14) (by rfl) (by rw [got14]; exact h.running)
    rw [got14, show e.mkEvent (instrs)[14]! s14 = _ from (congrFun (congrFun hi.mkEvent (instrs)[14]!) s14).trans obs14] at one
    exact one
  have walk := one (s := s0) (t := s1) (i := ⟨0, by decide⟩) hi h.loaded h.running at0 (by rfl) (by rfl) got0 obs0 _ _
    (one (s := s1) (t := s2) (i := ⟨1, by decide⟩) hi h.loaded h.running at1 (by rfl) (by rfl) got1 obs1 _ _
    (one (s := s2) (t := s3) (i := ⟨2, by decide⟩) hi h.loaded h.running at2 (by rfl) (by rfl) got2 obs2 _ _
    (one (s := s3) (t := s4) (i := ⟨3, by decide⟩) hi h.loaded h.running at3 (by rfl) (by rfl) got3 obs3 _ _
    (one (s := s4) (t := s5) (i := ⟨4, by decide⟩) hi h.loaded h.running at4 (by rfl) (by rfl) got4 obs4 _ _
    (one (s := s5) (t := s6) (i := ⟨5, by decide⟩) hi h.loaded h.running at5 (by rfl) (by rfl) got5 obs5 _ _
    (one (s := s6) (t := s7) (i := ⟨6, by decide⟩) hi h.loaded h.running at6 (by rfl) (by rfl) got6 obs6 _ _
    (one (s := s7) (t := s8) (i := ⟨7, by decide⟩) hi h.loaded h.running at7 (by rfl) (by rfl) got7 obs7 _ _
    (one (s := s8) (t := s9) (i := ⟨8, by decide⟩) hi h.loaded h.running at8 (by rfl) (by rfl) got8 obs8 _ _
    (one (s := s9) (t := s10) (i := ⟨9, by decide⟩) hi h.loaded h.running at9 (by rfl) (by rfl) got9 obs9 _ _
    (one (s := s10) (t := s11) (i := ⟨10, by decide⟩) hi h.loaded h.running at10 (by rfl) (by rfl) got10 obs10 _ _
    (one (s := s11) (t := s12) (i := ⟨11, by decide⟩) hi h.loaded h.running at11 (by rfl) (by rfl) got11 obs11 _ _
    (one (s := s12) (t := s13) (i := ⟨12, by decide⟩) hi h.loaded h.running at12 (by rfl) (by rfl) got12 obs12 _ _
    (one (s := s13) (t := s14) (i := ⟨13, by decide⟩) hi hmem h.running at13 (by rfl) (by rfl) got13 obs13 _ _ w14)))))))))))))
  have hstatus : (get f 0).toNat = Status.OK := by
    simp only [f, getPc, s14, getNext, getPutSame _ 0 _ (by decide)]
    rfl
  have hv : val.toNat = room k m a := room_bv k he
  refine ⟨f, walk, ⟨⟨rfl, rfl, ?_, ?_⟩, rfl⟩, (result_iff k he).mpr ⟨hstatus, ?_⟩, ?_⟩
  · intro i lo up
    change get f i = get e.state i
    rw [show f = s14.setPC (ret e) from rfl, getPc]
    exact saved i (Nat.le_trans (by decide : 18 ≤ 19) lo) (Nat.le_trans up (by decide : 29 ≤ 30))
  · change get f 18 = get e.state 18
    rw [show f = s14.setPC (ret e) from rfl, getPc]
    exact saved 18 (by decide) (by decide)
  · rw [← hv]
    exact ⟨val.isLt, readLE_write64 e.state.mem a.out val he.outFits⟩
  · intro p hp
    change (e.state.mem.write64 (addr a.out) val).read8 p = m p
    rw [read8_write64_outside _ _ he.outFits _ _ hp, h.memory]

private theorem canReadFootprint (e : Env) {m : Lantern.Reference.Memory} {a : Args}
    (he : Entry k m a) (q : Lantern.Reference.Address) (hq : q ∈ dataBytes e false (footprint e a)) :
    Within a.view (viewBytes k) q := by
  have h := (List.mem_filter.mp hq).1
  change q ∈ (DataAccess.mk false (addr (a.view + 0)) 8).addresses ++
    (DataAccess.mk false (addr (a.view + 8)) 8).addresses ++
    (DataAccess.mk false (addr (a.view + 16)) 8).addresses ++
    (DataAccess.mk false (addr (a.view + 24)) 8).addresses ++ [] at h
  simp only [List.mem_append, List.not_mem_nil, or_false] at h
  rcases h with ((h|h)|h)|h
  · obtain ⟨j,hj,rfl⟩ := List.mem_map.mp h
    exact addr_within_sub he.viewFit (by decide : 0 + 8 ≤ 32) (List.mem_range.mp hj)
  · obtain ⟨j,hj,rfl⟩ := List.mem_map.mp h
    exact addr_within_sub he.viewFit (by decide : 8 + 8 ≤ 32) (List.mem_range.mp hj)
  · obtain ⟨j,hj,rfl⟩ := List.mem_map.mp h
    exact addr_within_sub he.viewFit (by decide : 16 + 8 ≤ 32) (List.mem_range.mp hj)
  · obtain ⟨j,hj,rfl⟩ := List.mem_map.mp h
    exact addr_within_sub he.viewFit (by decide : 24 + 8 ≤ 32) (List.mem_range.mp hj)

private theorem canWriteFootprint (e : Env) {m : Lantern.Reference.Memory} {a : Args}
    (he : Entry k m a) (q : Lantern.Reference.Address) (hq : q ∈ dataBytes e true (footprint e a)) :
    Within a.out 8 q := by
  have h := (List.mem_filter.mp hq).1
  change q ∈ (DataAccess.mk true (addr a.out) 8).addresses ++ [] at h
  rw [List.append_nil] at h
  obtain ⟨j,hj,rfl⟩ := List.mem_map.mp h
  exact addr_within_sub he.outFits (by decide : 0 + 8 ≤ 8) (List.mem_range.mp hj)

theorem equal : (spec k).Equal .arm64 stepBound (machine) := by
  intro e m a he ha
  obtain ⟨t, walk, retOk, postOk, frame⟩ := execution e m a he ha
  refine ⟨⟨t, project e t (footprint e a), footprint e a, walk, rfl⟩, ?_⟩
  intro f run ex
  obtain ⟨trace, hw, rfl⟩ := ex
  obtain ⟨rfl, rfl⟩ := DWalk.unique hw walk
  refine ⟨⟨postOk, fun q hq => Or.inl (canWriteFootprint e he q hq),
    fun q hq => Or.inl (canReadFootprint e he q hq), fun q hq _ _ => frame q hq,
    fun _ _ h => h.elim, fun _ => rfl, ?_, ?_, Nat.le_refl 15, rfl⟩, retOk⟩
  · intro c hc
    exact (List.not_mem_nil hc).elim
  · change stackUse e (footprint e a) ≤ 0
    apply Nat.le_of_eq
    apply stackUse_eq_zero_of_sp
    intro ev hev
    simp only [footprint, List.mem_cons, List.not_mem_nil, or_false] at hev
    rcases hev with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> rfl

theorem publicTrace : (spec k).PublicTrace (machine) := by
  intro e₁ e₂ m₁ m₂ a f₁ f₂ run₁ run₂ he₁ he₂ ha₁ ha₂ hp _ ex₁ ex₂
  obtain ⟨_, hw₁, _⟩ := execution e₁ m₁ a he₁ ha₁
  obtain ⟨_, hw₂, _⟩ := execution e₂ m₂ a he₂ ha₂
  obtain ⟨t₁, hx₁, rfl⟩ := ex₁
  obtain ⟨t₂, hx₂, rfl⟩ := ex₂
  rw [(DWalk.unique hx₁ hw₁).2, (DWalk.unique hx₂ hw₂).2]
  rcases hp with ⟨hb, hz, _, hk, _, hs, _⟩
  have hd (w : Bool) : dataBytes e₁ w (footprint e₁ a) = dataBytes e₂ w (footprint e₂ a) := by
    simp only [dataBytes, footprint, pcAt, stack, image, hb, hz, hk, hs]
  exact ⟨hd false, hd true, rfl, rfl, rfl⟩

private def controlExecution (e : Env) (f : State) (pcs : List Lantern.Reference.Address) : Prop :=
  ∃ trace, DWalk e.prog e.mkEvent 0 e.state f trace ∧ pcs = trace.map Event.pc

abbrev ControlTrace := Lantern.Reference.NodeForkLimit.ControlTrace k machine controlExecution

theorem controlTrace : ControlTrace := by
  intro e₁ e₂ m₁ m₂ a f₁ f₂ pcs₁ pcs₂ he₁ he₂ ha₁ ha₂ hp _ ex₁ ex₂
  obtain ⟨_, hw₁, _⟩ := execution e₁ m₁ a he₁ ha₁
  obtain ⟨_, hw₂, _⟩ := execution e₂ m₂ a he₂ ha₂
  obtain ⟨t₁, hx₁, rfl⟩ := ex₁
  obtain ⟨t₂, hx₂, rfl⟩ := ex₂
  rw [(DWalk.unique hx₁ hw₁).2, (DWalk.unique hx₂ hw₂).2]
  simp only [footprint, pcAt, hp.1, hp.2.2.2.2.2.1]

private def sampleArgs : Args := ⟨.mainnet, 0x2000038, 0x2100000⟩
private def sampleBase : Lantern.Reference.Address := 0x37b040
private def sampleProg : Program := .ofWords sampleBase (words).toList
private def sampleData (q : Lantern.Reference.Address) : BitVec 8 :=
  if q = 0x2000038 then 88 else 0
private def sampleMem : Arm64.Memory := {
  cells := fun p => if sampleBase.toNat ≤ p.toNat ∧ p.toNat < sampleBase.toNat + 60 then
    some (some Perm.rx, (sampleProg).code[(p - sampleBase).toNat]!)
    else some (some Perm.rw, sampleData p)
}
private def sampleEnv : Env := {
  state := {
    pc := sampleBase
    sp := 0x3000000
    regs := (RegFile.empty.write 0 (addr sampleArgs.view)).write 1 (addr sampleArgs.out)
    mem := (sampleMem)
    status := .Running
  }
  prog := (sampleProg)
  base := sampleBase
  textBytes := 60
  calleeName := fun _ => ""
  mkEvent := event
  stackBytes := 0
  entryOffset := 0
}

private theorem sampleLoaded : (sampleProg).CodeLoaded (sampleMem) := by
  unfold Program.CodeLoaded
  refine ⟨by decide, by decide, ?_⟩
  intro i hi
  change i < 60 at hi
  have hp : (sampleBase + addr i).toNat = 0x37b040 + i := by
    rw [BitVec.toNat_add, BitVec.toNat_ofNat, show sampleBase.toNat = 0x37b040 from rfl,
      Nat.mod_eq_of_lt (by omega : i < 2 ^ 64), Nat.mod_eq_of_lt (by omega)]
  have hi' : (sampleBase + addr i - sampleBase).toNat = i := by
    rw [show sampleBase + addr i - sampleBase = addr i by bv_omega]
    rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]
  have hc : (sampleMem).cells (sampleBase + addr i) = some (some Perm.rx, (sampleProg).code[i]) := by
    simp only [sampleMem, hp, show sampleBase.toNat = 0x37b040 from rfl, hi']
    rw [ite_eq_left (by omega : 0x37b040 ≤ 0x37b040 + i ∧ 0x37b040 + i < 0x37b040 + 60),
      getElem!_pos (sampleProg).code i hi]
  change (sampleMem).read8 (sampleBase + addr i) = _ ∧ (sampleMem).perm (sampleBase + addr i) = some Perm.rx ∧
    (sampleMem).isLazyFree (sampleBase + addr i) = false
  simp [Arm64.Memory.read8, Arm64.Memory.perm, Arm64.Memory.isLazyFree, hc] <;> exact ⟨rfl, rfl⟩

private theorem samplePerm (q : Lantern.Reference.Address) (hq : 0x37b040 + 60 ≤ q.toNat) :
    (sampleMem).canRead q 1 = true ∧ (sampleMem).canWrite q 1 = true := by
  have hc : (sampleMem).cells q = some (some Perm.rw, sampleData q) := by
    change (if 0x37b040 ≤ q.toNat ∧ q.toNat < 0x37b040 + 60 then _ else _) = _
    rw [ite_eq_right (by omega : ¬(0x37b040 ≤ q.toNat ∧ q.toNat < 0x37b040 + 60))]
  simp only [Arm64.Memory.canRead, Arm64.Memory.canWrite, Arm64.Memory.allPerm, Arm64.Memory.allNoLazyFree,
    Arm64.Memory.perm, Arm64.Memory.isLazyFree, hc]
  exact ⟨rfl, rfl⟩

theorem nonVacuity : ∃ e m a, (spec k).entry m a ∧ (machine).admissible e m a := by
  refine ⟨(sampleEnv), (sampleMem).read8, sampleArgs, ?_, ?_⟩
  · change Entry k (sampleMem).read8 sampleArgs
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
      | 0 | 1 => rfl
      | _ + 2 => change _ < 2 at hi; omega
    · intro q hq
      change 0x3000000 - 0 ≤ q.toNat ∧ q.toNat < 0x3000000 at hq
      omega
    · intro q hq h
      change 0x2100000 ≤ q.toNat ∧ q.toNat < 0x2100000 + 8 at hq
      change 0x37b040 ≤ q.toNat ∧ q.toNat < 0x37b040 + 60 at h
      omega
    · intro q hq
      change 0x3000000 - 0 ≤ q.toNat ∧ q.toNat < 0x3000000 at hq
      omega
    · intro q hq
      change 0x2000038 ≤ q.toNat ∧ q.toNat < 0x2000038 + 32 at hq
      exact ((samplePerm) q (by omega)).1
    · intro q hq
      change 0x2100000 ≤ q.toNat ∧ q.toNat < 0x2100000 + 8 at hq
      exact (samplePerm) q (by omega)

end Lantern.ARM64.lantern_node_max_blobs
