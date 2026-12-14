import LanternReference.AppHexDigit
import LanternModels.ARM64.lantern_app_hex_digitImage
import LanternProofs.ARM64.lantern_app_store_slot.Loop

namespace Lantern.ARM64.lantern_app_hex_digit

open Arm64 Lantern.Contract Lantern.Models Lantern.Models.ARM64
open Lantern.Reference Lantern.Reference.AppHexDigit
open Lantern.Proofs.ARM64.Contract Lantern.Proofs.ARM64.Helpers Lantern.Proofs.ARM64.Helpers.Mem
open Lantern.Proofs.ARM64.lantern_app_store_slot
  (r get put load movZ regOp retInst event loadStep movZStep immOp subResult cmpStep subC subZ addRegStep subRegStep retStep
    getPutSame getPutOther getNext getPc pcAt advancePcAt)

set_option linter.unusedSimpArgs false
set_option maxHeartbeats 1200000

abbrev stepBound (_ : Lantern.Reference.Memory) (_ : Args) : Nat := 18

abbrev words := lantern_app_hex_digit.words0
private def readField (dst base : Nat) (off : BitVec 64) : Instr :=
  .ldr .W64 .X64 false (r dst) (.Offset (r base) off)

private def chooseCC (d l r' : Nat) : Instr :=
  .condSelect .W64 .CSEL (r d) (r l) (r r') .CC

private abbrev combine : Instr := .logicalShift .W64 .ORR (r 9) (r 9) (r 11) .LSL 0
private def publish : Instr := .str .X64 (r 9) (.Offset (r 1) 0)

def instrs : Array Instr :=
  #[readField 9 0 0,
    movZ 11 48,
    regOp .SUB (r 10) (r 9) (r 11),
    movZ 11 32,
    combine,
    movZ 11 97,
    regOp .SUB (r 9) (r 9) (r 11),
    movZ 11 10,
    regOp .ADD (r 12) (r 9) (r 11),
    movZ 13 6,
    regOp .SUBS .xzr (r 9) (r 13),
    movZ 9 16,
    chooseCC 9 12 9,
    regOp .SUBS .xzr (r 10) (r 11),
    chooseCC 9 10 9,
    publish,
    movZ 0 0,
    retInst]

theorem decoded (i : Fin 18) : decode (words)[i.val]! = some (instrs)[i.val]! := by decide +revert

def program (e : Env) : Program := .ofWords e.base (words).toList

structure Image (e : Env) : Prop where
  offset : e.entryOffset = 0
  size : e.textBytes = 72
  prog : e.prog = program e
  mkEvent : e.mkEvent = event

def admitted (e : Env) (m : Lantern.Reference.Memory) (a : Args) : Prop :=
  Image e ∧ Admissible (argsList a) 0 (spec.readable m a) (spec.writable m a) e m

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
    (placed : e.prog.CodeLoaded s.mem) {i : Fin 18} (pc : s.pc = pcAt e i.val) :
    e.prog.fetchMem s.mem s.pc = some (instrs)[i.val]! := by
  rw [h.prog] at placed ⊢
  rw [pc, pcAt, program, fetch_word_at _ _ _ placed ⟨i.val, i.isLt⟩]
  have ix : i.val < (words).size := i.isLt
  simpa only [getElem!_pos (words) i.val ix] using decoded i

private theorem condCC (x y : BitVec 64) :
    ConditionHolds .CC (AddWithCarry64 x (~~~y) true).2 = decide (x < y) := by
  change (!(AddWithCarry64 x (~~~y) true).2.c) = _
  rw [subC]
  apply Bool.eq_iff_iff.mpr
  simp only [Bool.not_eq_true', decide_eq_false_iff_not, decide_eq_true_eq, BitVec.lt_def, Nat.not_le]

private theorem selectCC (p : Program) (s : State) (d l j : Nat) :
    p.evalInst (chooseCC d l j) s =
      (put s d (if ConditionHolds .CC s.pstate then get s l else get s j)).advancePC := by
  unfold Program.evalInst execInstWithSvc chooseCC execCondSelect
  by_cases hc : ConditionHolds .CC s.pstate = true <;>
    simp [State.writeReg, State.readReg, hc] <;> rfl

private theorem getPS (s : State) (p : PState) (i : Nat) : get (s.setPState p) i = get s i := rfl

private theorem combineStep (p : Program) (s : State) :
    p.evalInst combine s = (put s 9 (get s 9 ||| get s 11)).advancePC := by
  simp [Program.evalInst, execInstWithSvc, shiftVal, shift64, evalLogical, State.readReg, State.writeReg]

private theorem loadField (p : Program) (s : State) (dst base : Nat) (off : BitVec 64)
    (hc : s.mem.canRead (get s base + off) 8 = true) :
    p.evalInst (readField dst base off) s =
      (put s dst (s.mem.read64 (get s base + off))).advancePC := by
  change s.mem.canRead (s.readReg64 (.gpr (BitVec.ofNat 5 base)) + off) 8 = true at hc
  simp [Program.evalInst, execInstWithSvc, readField, execLdr, checkAddrSPAligned, checkRegSPAligned,
    evalAddrMode, AddrMode.baseReg, MemWidth.bytes, Memory.readSized, argReg, hc]
  <;> rfl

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
  have hsize : e.prog.code.length = 72 := by
    rw [h.prog, program, ofWords_code_length]
    decide
  have hbase : e.prog.base = e.base := by rw [h.prog, program]; rfl
  have hout : ¬Within out 8 (e.prog.base + addr i) := fun hw => by
    apply apart _ hw
    rw [hbase, hsize] at hfit
    have hi' : i < 72 := hsize ▸ hi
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
  [rd 0 (a.view + 0), quiet 1, quiet 2, quiet 3, quiet 4, quiet 5, quiet 6, quiet 7, quiet 8, quiet 9, quiet 10, quiet 11, quiet 12, quiet 13, quiet 14,
   ⟨pcAt e 15, e.state.sp, [⟨true, addr a.out, 8⟩], none⟩, quiet 16, quiet 17]

private theorem uintRead (e : Env) {m : Lantern.Reference.Memory} {a : Args}
    (ha : admitted e m a) (p : Nat) : e.state.mem.read64 (addr p) = addr (u64At m p) := by
  apply BitVec.eq_of_toNat_eq
  rw [read64_toNat_eq_u64At _ _ ha.2.memory, BitVec.toNat_ofNat,
    Nat.mod_eq_of_lt (SeenSize.u64At_lt m p)]

private abbrev Fragment (e : Env) (s t : State) (ev : Event) : Prop :=
  ∀ f events, DWalk e.prog e.mkEvent 0 t f events → DWalk e.prog e.mkEvent 0 s f (ev :: events)

private theorem one {e : Env} {s t : State} {ev : Event} {i : Fin 18}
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
    (he : Entry m a) (ha : admitted e m a) :
    ∃ f, DWalk e.prog e.mkEvent 0 e.state f (footprint e a) ∧ (machine).returned e f ∧
      spec.result m a (get f 0).toNat f.mem.read8 ∧
      (∀ p, ¬spec.writable m a p → f.mem.read8 p = m p) := by
  have hi := ha.1
  have h := ha.2
  let s0 := e.state
  have fromArg : get s0 0 = addr a.view := h.argRegs 0 (by simp [argsList])
  have outArg : get s0 1 = addr a.out := h.argRegs 1 (by simp [argsList])
  let base := addr (u64At m a.view)
  let val := pick m a
  let s1 := (put s0 9 (base)).advancePC
  let s2 := (put s1 11 (48)).advancePC
  let s3 := (put s2 10 (base - 48)).advancePC
  let s4 := (put s3 11 (32)).advancePC
  let s5 := (put s4 9 (base ||| 32)).advancePC
  let s6 := (put s5 11 (97)).advancePC
  let s7 := (put s6 9 ((base ||| 32) - 97)).advancePC
  let s8 := (put s7 11 (10)).advancePC
  let s9 := (put s8 12 (((base ||| 32) - 97) + 10)).advancePC
  let s10 := (put s9 13 (6)).advancePC
  let s11 := (s10.setPState (AddWithCarry64 ((base ||| 32) - 97) (~~~(6)) true).2).advancePC
  let s12 := (put s11 9 (16)).advancePC
  let s13 := (put s12 9 (if ((base ||| 32) - 97 : BitVec 64)  < (6 : BitVec 64) then (((base ||| 32) - 97) + 10) else (16))).advancePC
  let s14 := (s13.setPState (AddWithCarry64 (base - 48) (~~~(10)) true).2).advancePC
  let s15 := (put s14 9 val).advancePC
  let post := s0.mem.write64 (addr a.out) val
  let s16 := (s15.setMem post).advancePC
  let s17 := (put s16 0 0).advancePC
  let f := s17.setPC (ret e)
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
  have at15 : s15.pc = pcAt e 15 := advancePcAt at14
  have at16 : s16.pc = pcAt e 16 := advancePcAt at15
  have at17 : s17.pc = pcAt e 17 := advancePcAt at16
  have in0 : get s0 0 + 0 = addr (a.view + 0) := by
    simp (config := {decide := true}) only [getNext, getPutOther, fromArg, addr, BitVec.ofNat_add]
    <;> rfl
  have got0 : e.prog.evalInst (instrs)[0]! s0 = s1 := by
    have perm : s0.mem.canRead (get s0 0 + 0) 8 = true := by
      rw [in0]
      exact canRead8_of_canRead1 _ _ (fun _ hj => h.readPerm _ (addr_within_sub he.viewFit (by decide : 0 + 8 ≤ 8) hj))
    rw [show instrs[0]! = readField 9 0 0 from rfl, loadField _ _ _ _ _ perm, in0,
      show s0.mem = e.state.mem from rfl, uintRead e ha]
    <;> rfl
  have got1 : e.prog.evalInst (instrs)[1]! s1 = s2 := by
    exact movZStep e.prog s1 11 48
  have got2 : e.prog.evalInst (instrs)[2]! s2 = s3 := by
    change e.prog.evalInst (regOp .SUB (r 10) (r 9) (r 11)) s2 = _
    rw [subRegStep]
    simp (config := {decide := true}) only [s3, s2, s1, getPS, getNext, getPutSame, getPutOther, val, pick, decodeByte, base]
    <;> rfl
  have got3 : e.prog.evalInst (instrs)[3]! s3 = s4 := by
    exact movZStep e.prog s3 11 32
  have got4 : e.prog.evalInst (instrs)[4]! s4 = s5 := by
    change e.prog.evalInst (combine) s4 = _
    rw [combineStep]
    simp (config := {decide := true}) only [s5, s4, s3, s2, s1, getPS, getNext, getPutSame, getPutOther, val, pick, decodeByte, base]
    <;> rfl
  have got5 : e.prog.evalInst (instrs)[5]! s5 = s6 := by
    exact movZStep e.prog s5 11 97
  have got6 : e.prog.evalInst (instrs)[6]! s6 = s7 := by
    change e.prog.evalInst (regOp .SUB (r 9) (r 9) (r 11)) s6 = _
    rw [subRegStep]
    simp (config := {decide := true}) only [s7, s6, s5, s4, s3, s2, s1, getPS, getNext, getPutSame, getPutOther, val, pick, decodeByte, base]
    <;> rfl
  have got7 : e.prog.evalInst (instrs)[7]! s7 = s8 := by
    exact movZStep e.prog s7 11 10
  have got8 : e.prog.evalInst (instrs)[8]! s8 = s9 := by
    change e.prog.evalInst (regOp .ADD (r 12) (r 9) (r 11)) s8 = _
    rw [addRegStep]
    simp (config := {decide := true}) only [s9, s8, s7, s6, s5, s4, s3, s2, s1, getPS, getNext, getPutSame, getPutOther, val, pick, decodeByte, base]
    <;> rfl
  have got9 : e.prog.evalInst (instrs)[9]! s9 = s10 := by
    exact movZStep e.prog s9 13 6
  have got10 : e.prog.evalInst (instrs)[10]! s10 = s11 := by
    change e.prog.evalInst (regOp .SUBS .xzr (r 9) (r 13)) s10 = _
    rw [cmpStep]
    simp (config := {decide := true}) only [s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, getPS, getNext, getPutSame, getPutOther, val, pick, decodeByte, base]
    <;> rfl
  have got11 : e.prog.evalInst (instrs)[11]! s11 = s12 := by
    exact movZStep e.prog s11 9 16
  have got12 : e.prog.evalInst (instrs)[12]! s12 = s13 := by
    change e.prog.evalInst (chooseCC 9 12 9) s12 = _
    have hc : ConditionHolds .CC s12.pstate = decide (((base ||| 32) - 97 : BitVec 64)  < (6 : BitVec 64)) := condCC _ _
    rw [selectCC, hc]
    simp only [decide_eq_true_eq]
    simp (config := {decide := true}) only [s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, getPS, getNext, getPutSame, getPutOther, val, pick, decodeByte, base]
    <;> rfl
  have got13 : e.prog.evalInst (instrs)[13]! s13 = s14 := by
    change e.prog.evalInst (regOp .SUBS .xzr (r 10) (r 11)) s13 = _
    rw [cmpStep]
    simp (config := {decide := true}) only [s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, getPS, getNext, getPutSame, getPutOther, val, pick, decodeByte, base]
    <;> rfl
  have got14 : e.prog.evalInst (instrs)[14]! s14 = s15 := by
    change e.prog.evalInst (chooseCC 9 10 9) s14 = _
    have hc : ConditionHolds .CC s14.pstate = decide ((base - 48 : BitVec 64)  < (10 : BitVec 64)) := condCC _ _
    rw [selectCC, hc]
    simp only [decide_eq_true_eq]
    simp (config := {decide := true}) only [s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, getPS, getNext, getPutSame, getPutOther, val, pick, decodeByte, base]
    <;> rfl
  have out15 : get s15 1 = addr a.out := by
    simp (config := {decide := true}) only [s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, getPS, getNext, getPutOther, outArg]
  have got15 : e.prog.evalInst (instrs)[15]! s15 = s16 := by
    have perm : s15.mem.canWrite (get s15 1) 8 = true := by
      rw [out15]
      exact canWrite8_of_canWrite1 _ _ (fun _ hj => (h.writePerm _ (addr_within_sub he.outFits (by decide : 0 + 8 ≤ 8) hj)).2)
    change e.prog.evalInst publish s15 = _
    rw [storeStep _ _ perm, out15]
    simp (config := {decide := true}) only [s16, s15, getNext, getPutSame, post]
    rfl
  have got16 : e.prog.evalInst (instrs)[16]! s16 = s17 := movZStep e.prog s16 0 0
  have saved (i : Nat) (lo : 18 ≤ i) (up : i ≤ 30) : get s17 i = get e.state i := by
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
    have hn13 : BitVec.ofNat 5 i ≠ BitVec.ofNat 5 13 := by
      intro heq; have hx := congrArg BitVec.toNat heq
      rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega : i < 2 ^ 5)] at hx
      change i = 13 at hx; omega
    have getMem (s : State) (m : Arm64.Memory) (j : Nat) : get (s.setMem m) j = get s j := rfl
    simp only [s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, getNext, getPS, getMem, s0,
      getPutOther _ _ _ _ hn0,
      getPutOther _ _ _ _ hn9,
      getPutOther _ _ _ _ hn11,
      getPutOther _ _ _ _ hn10,
      getPutOther _ _ _ _ hn12,
      getPutOther _ _ _ _ hn13]
  have got17 : e.prog.evalInst (instrs)[17]! s17 = f := by
    change e.prog.evalInst retInst s17 = _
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
    exact congrArg (fun p => Event.mk p e.state.sp [] none) at3
  have obs4 : event (instrs)[4]! s4 = (footprint e a)[4]! := by
    exact congrArg (fun p => Event.mk p e.state.sp [] none) at4
  have obs5 : event (instrs)[5]! s5 = (footprint e a)[5]! := by
    exact congrArg (fun p => Event.mk p e.state.sp [] none) at5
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
  have obs12 : event (instrs)[12]! s12 = (footprint e a)[12]! := by
    exact congrArg (fun p => Event.mk p e.state.sp [] none) at12
  have obs13 : event (instrs)[13]! s13 = (footprint e a)[13]! := by
    exact congrArg (fun p => Event.mk p e.state.sp [] none) at13
  have obs14 : event (instrs)[14]! s14 = (footprint e a)[14]! := by
    exact congrArg (fun p => Event.mk p e.state.sp [] none) at14
  have out15' : (evalAddrMode s15 (.Offset (r 1) 0)).1 = addr a.out := by
    change get s15 1 + 0 = addr a.out
    exact (BitVec.add_zero _).trans out15
  have obs15 : event (instrs)[15]! s15 = (footprint e a)[15]! := by
    exact Event.mk.injEq .. |>.mpr ⟨at15, rfl, congrArg (fun p => [DataAccess.mk true p 8]) out15', rfl⟩
  have obs16 : event (instrs)[16]! s16 = (footprint e a)[16]! := by
    exact congrArg (fun p => Event.mk p e.state.sp [] none) at16
  have obs17 : event (instrs)[17]! s17 = (footprint e a)[17]! := by
    exact congrArg (fun p => Event.mk p e.state.sp [] none) at17
  have w17 : DWalk e.prog e.mkEvent 0 s17 f [(footprint e a)[17]!] := by
    have one := DWalk.last (s := s17) (prog := e.prog) (mkEv := e.mkEvent) h.running
      (fetch (s := s17) (i := ⟨17, by decide⟩) hi hmem at17) (by rfl) (by rw [got17]; exact h.running)
    rw [got17, show e.mkEvent (instrs)[17]! s17 = _ from (congrFun (congrFun hi.mkEvent (instrs)[17]!) s17).trans obs17] at one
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
    (one (s := s13) (t := s14) (i := ⟨13, by decide⟩) hi h.loaded h.running at13 (by rfl) (by rfl) got13 obs13 _ _
    (one (s := s14) (t := s15) (i := ⟨14, by decide⟩) hi h.loaded h.running at14 (by rfl) (by rfl) got14 obs14 _ _
    (one (s := s15) (t := s16) (i := ⟨15, by decide⟩) hi h.loaded h.running at15 (by rfl) (by rfl) got15 obs15 _ _
    (one (s := s16) (t := s17) (i := ⟨16, by decide⟩) hi hmem h.running at16 (by rfl) (by rfl) got16 obs16 _ _ w17))))))))))))))))
  have hstatus : (get f 0).toNat = Status.OK := by
    simp only [f, getPc, s17, getNext, getPutSame _ 0 _ (by decide)]
    rfl
  have hv : val.toNat = room m a := rfl
  refine ⟨f, walk, ⟨⟨rfl, rfl, ?_, ?_⟩, rfl⟩, (result_iff he).mpr ⟨hstatus, ?_⟩, ?_⟩
  · intro i lo up
    change get f i = get e.state i
    rw [show f = s17.setPC (ret e) from rfl, getPc]
    exact saved i (Nat.le_trans (by decide : 18 ≤ 19) lo) (Nat.le_trans up (by decide : 29 ≤ 30))
  · change get f 18 = get e.state 18
    rw [show f = s17.setPC (ret e) from rfl, getPc]
    exact saved 18 (by decide) (by decide)
  · rw [← hv]
    exact ⟨val.isLt, readLE_write64 e.state.mem a.out val he.outFits⟩
  · intro p hp
    change (e.state.mem.write64 (addr a.out) val).read8 p = m p
    rw [read8_write64_outside _ _ he.outFits _ _ hp, h.memory]

private theorem canReadFootprint (e : Env) {m : Lantern.Reference.Memory} {a : Args}
    (he : Entry m a) (q : Lantern.Reference.Address) (hq : q ∈ dataBytes e false (footprint e a)) :
    Within a.view 8 q := by
  have h := (List.mem_filter.mp hq).1
  change q ∈ (DataAccess.mk false (addr (a.view + 0)) 8).addresses ++
 [] at h
  simp only [List.mem_append, List.not_mem_nil, or_false] at h
  · obtain ⟨j,hj,rfl⟩ := List.mem_map.mp h
    exact addr_within_sub he.viewFit (by decide : 0 + 8 ≤ 8) (List.mem_range.mp hj)

private theorem canWriteFootprint (e : Env) {m : Lantern.Reference.Memory} {a : Args}
    (he : Entry m a) (q : Lantern.Reference.Address) (hq : q ∈ dataBytes e true (footprint e a)) :
    Within a.out 8 q := by
  have h := (List.mem_filter.mp hq).1
  change q ∈ (DataAccess.mk true (addr a.out) 8).addresses ++ [] at h
  rw [List.append_nil] at h
  obtain ⟨j,hj,rfl⟩ := List.mem_map.mp h
  exact addr_within_sub he.outFits (by decide : 0 + 8 ≤ 8) (List.mem_range.mp hj)

theorem equal : spec.Equal .arm64 stepBound (machine) := by
  intro e m a he ha
  obtain ⟨t, walk, retOk, postOk, frame⟩ := execution e m a he ha
  refine ⟨⟨t, project e t (footprint e a), footprint e a, walk, rfl⟩, ?_⟩
  intro f run ex
  obtain ⟨trace, hw, rfl⟩ := ex
  obtain ⟨rfl, rfl⟩ := DWalk.unique hw walk
  refine ⟨⟨postOk, fun q hq => Or.inl (canWriteFootprint e he q hq),
    fun q hq => Or.inl (canReadFootprint e he q hq), fun q hq _ _ => frame q hq,
    fun _ _ h => h.elim, fun _ => rfl, ?_, ?_, Nat.le_refl 18, rfl⟩, retOk⟩
  · intro c hc
    exact (List.not_mem_nil hc).elim
  · change stackUse e (footprint e a) ≤ 0
    apply Nat.le_of_eq
    apply stackUse_eq_zero_of_sp
    intro ev hev
    simp only [footprint, List.mem_cons, List.not_mem_nil, or_false] at hev
    rcases hev with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> rfl

theorem publicTrace : spec.PublicTrace (machine) := by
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

def controlExecution (e : Env) (f : State) (pcs : List Lantern.Reference.Address) : Prop :=
  ∃ trace, DWalk e.prog e.mkEvent 0 e.state f trace ∧ pcs = trace.map Event.pc

abbrev ControlTrace := Lantern.Reference.AppHexDigit.ControlTrace machine controlExecution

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
  if q = 0x2000038 then 0 else 0
private def sampleMem : Arm64.Memory := {
  cells := fun p => if sampleBase.toNat ≤ p.toNat ∧ p.toNat < sampleBase.toNat + 72 then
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
  textBytes := 72
  calleeName := fun _ => ""
  mkEvent := event
  stackBytes := 0
  entryOffset := 0
}

private theorem sampleLoaded : (sampleProg).CodeLoaded (sampleMem) := by
  unfold Program.CodeLoaded
  refine ⟨by decide, by decide, ?_⟩
  intro i hi
  change i < 72 at hi
  have hp : (sampleBase + addr i).toNat = 0x37b040 + i := by
    rw [BitVec.toNat_add, BitVec.toNat_ofNat, show sampleBase.toNat = 0x37b040 from rfl,
      Nat.mod_eq_of_lt (by omega : i < 2 ^ 64), Nat.mod_eq_of_lt (by omega)]
  have hi' : (sampleBase + addr i - sampleBase).toNat = i := by
    rw [show sampleBase + addr i - sampleBase = addr i by bv_omega]
    rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]
  have hc : (sampleMem).cells (sampleBase + addr i) = some (some Perm.rx, (sampleProg).code[i]) := by
    simp only [sampleMem, hp, show sampleBase.toNat = 0x37b040 from rfl, hi']
    rw [ite_eq_left (by omega : 0x37b040 ≤ 0x37b040 + i ∧ 0x37b040 + i < 0x37b040 + 72),
      getElem!_pos (sampleProg).code i hi]
  change (sampleMem).read8 (sampleBase + addr i) = _ ∧ (sampleMem).perm (sampleBase + addr i) = some Perm.rx ∧
    (sampleMem).isLazyFree (sampleBase + addr i) = false
  simp [Arm64.Memory.read8, Arm64.Memory.perm, Arm64.Memory.isLazyFree, hc] <;> exact ⟨rfl, rfl⟩

private theorem samplePerm (q : Lantern.Reference.Address) (hq : 0x37b040 + 72 ≤ q.toNat) :
    (sampleMem).canRead q 1 = true ∧ (sampleMem).canWrite q 1 = true := by
  have hc : (sampleMem).cells q = some (some Perm.rw, sampleData q) := by
    change (if 0x37b040 ≤ q.toNat ∧ q.toNat < 0x37b040 + 72 then _ else _) = _
    rw [ite_eq_right (by omega : ¬(0x37b040 ≤ q.toNat ∧ q.toNat < 0x37b040 + 72))]
  simp only [Arm64.Memory.canRead, Arm64.Memory.canWrite, Arm64.Memory.allPerm, Arm64.Memory.allNoLazyFree,
    Arm64.Memory.perm, Arm64.Memory.isLazyFree, hc]
  exact ⟨rfl, rfl⟩

theorem nonVacuity : ∃ e m a, spec.entry m a ∧ (machine).admissible e m a := by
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
      | 0 | 1 => rfl
      | _ + 2 => change _ < 2 at hi; omega
    · intro q hq
      change 0x3000000 - 0 ≤ q.toNat ∧ q.toNat < 0x3000000 at hq
      omega
    · intro q hq h
      change 0x2100000 ≤ q.toNat ∧ q.toNat < 0x2100000 + 8 at hq
      change 0x37b040 ≤ q.toNat ∧ q.toNat < 0x37b040 + 72 at h
      omega
    · intro q hq
      change 0x3000000 - 0 ≤ q.toNat ∧ q.toNat < 0x3000000 at hq
      omega
    · intro q hq
      change 0x2000038 ≤ q.toNat ∧ q.toNat < 0x2000038 + 8 at hq
      exact ((samplePerm) q (by omega)).1
    · intro q hq
      change 0x2100000 ≤ q.toNat ∧ q.toNat < 0x2100000 + 8 at hq
      exact (samplePerm) q (by omega)

end Lantern.ARM64.lantern_app_hex_digit
