import LanternReference.NodeSampled
import LanternModels.ARM64.lantern_node_sampledImage
import LanternProofs.ARM64.lantern_app_store_slot.Loop

namespace Lantern.ARM64.lantern_node_sampled

open Arm64 Lantern.Contract Lantern.Models Lantern.Models.ARM64
open Lantern.Reference Lantern.Reference.NodeSampled
open Lantern.Proofs.ARM64.Contract Lantern.Proofs.ARM64.Helpers Lantern.Proofs.ARM64.Helpers.Mem
open Lantern.Proofs.ARM64.lantern_app_store_slot
  (r get put load movZ regOp retInst event loadStep movZStep immOp subResult cmpStep subC subZ addRegStep subRegStep retStep
    getPutSame getPutOther getNext getPc pcAt advancePcAt)

set_option linter.unusedSimpArgs false
set_option maxHeartbeats 4000000

abbrev stepBound (_ : Lantern.Reference.Memory) (_ : Args) : Nat := 12

abbrev words := lantern_node_sampled.words0
private def readField (dst base : Nat) (off : BitVec 64) : Instr :=
  .ldr .W64 .X64 false (r dst) (.Offset (r base) off)

private def chooseCC (d l r' : Nat) : Instr :=
  .condSelect .W64 .CSEL (r d) (r l) (r r') .CC

private def hiOrZero : Instr := .condSelect .W64 .CSEL (r 10) (r 10) .xzr .CC
private def publish : Instr := .str .X64 (r 9) (.Offset (r 2) 0)

def instrs : Array Instr :=
  #[readField 9 0 0, readField 10 0 8, readField 11 1 0,
    .addSubImm .W64 .SUBS .xzr (r 11) 128 false, hiOrZero,
    .addSubImm .W64 .SUBS .xzr (r 11) 64 false, chooseCC 9 9 10,
    .dataProc2 .W64 .LSRV (r 9) (r 9) (r 11),
    .logicalImm .W64 .AND (r 9) (r 9) 1, publish, movZ 0 0, retInst]

theorem decoded (i : Fin 12) : decode (words)[i.val]! = some (instrs)[i.val]! := by decide +revert

def program (e : Env) : Program := .ofWords e.base (words).toList

structure Image (e : Env) : Prop where
  offset : e.entryOffset = 0
  size : e.textBytes = 48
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
    (placed : e.prog.CodeLoaded s.mem) {i : Fin 12} (pc : s.pc = pcAt e i.val) :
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
    simp [State.writeReg, State.readReg, hc]


private theorem chooseHigh (p : Program) (s : State) :
    p.evalInst hiOrZero s = (put s 10 (if ConditionHolds .CC s.pstate then get s 10 else 0)).advancePC := by
  unfold Program.evalInst execInstWithSvc hiOrZero execCondSelect
  by_cases hc : ConditionHolds .CC s.pstate = true <;>
    simp [State.writeReg, State.readReg, hc]
  rfl

private theorem getPS (s : State) (p : PState) (i : Nat) : get (s.setPState p) i = get s i := rfl

private theorem loadField (p : Program) (s : State) (dst base : Nat) (off : BitVec 64)
    (hc : s.mem.canRead (get s base + off) 8 = true) :
    p.evalInst (readField dst base off) s =
      (put s dst (s.mem.read64 (get s base + off))).advancePC := by
  change s.mem.canRead (s.readReg64 (.gpr (BitVec.ofNat 5 base)) + off) 8 = true at hc
  simp [Program.evalInst, execInstWithSvc, readField, execLdr, checkAddrSPAligned, checkRegSPAligned,
    evalAddrMode, AddrMode.baseReg, MemWidth.bytes, Memory.readSized, argReg, hc]
  rfl


private theorem storeStep (p : Program) (s : State)
    (hc : s.mem.canWrite (get s 2) 8 = true) :
    p.evalInst publish s = (s.setMem (s.mem.write64 (get s 2) (get s 9))).advancePC := by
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
  have hsize : e.prog.code.length = 48 := by
    rw [h.prog, program, ofWords_code_length]
    decide
  have hbase : e.prog.base = e.base := by rw [h.prog, program]; rfl
  have hout : ¬Within out 8 (e.prog.base + addr i) := fun hw => by
    apply apart _ hw
    rw [hbase, hsize] at hfit
    have hi' : i < 48 := hsize ▸ hi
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
  [rd 0 (a.view + 0), rd 1 (a.view + 8), rd 2 a.index, quiet 3, quiet 4, quiet 5, quiet 6, quiet 7,
   quiet 8, ⟨pcAt e 9, e.state.sp, [⟨true, addr a.out, 8⟩], none⟩, quiet 10, quiet 11]

private theorem uintRead (e : Env) {m : Lantern.Reference.Memory} {a : Args}
    (ha : admitted e m a) (p : Nat) : e.state.mem.read64 (addr p) = addr (u64At m p) := by
  apply BitVec.eq_of_toNat_eq
  rw [read64_toNat_eq_u64At _ _ ha.2.memory, BitVec.toNat_ofNat,
    Nat.mod_eq_of_lt (SeenSize.u64At_lt m p)]

private abbrev Fragment (e : Env) (s t : State) (ev : Event) : Prop :=
  ∀ f events, DWalk e.prog e.mkEvent 0 t f events → DWalk e.prog e.mkEvent 0 s f (ev :: events)

private theorem one {e : Env} {s t : State} {ev : Event} {i : Fin 12}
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

  have indexArg : get s0 1 = addr a.index := h.argRegs 1 (by simp [argsList])
  have outArg : get s0 2 = addr a.out := h.argRegs 2 (by simp [argsList])
  let base := addr (u64At m a.view)
  let rel := addr (u64At m (a.view + 8))
  let idx := addr (u64At m a.index)
  let val := pick m a
  let s1 := (put s0 9 base).advancePC
  let s2 := (put s1 10 rel).advancePC
  let s3 := (put s2 11 idx).advancePC
  let s4 := (s3.setPState (AddWithCarry64 idx (~~~128) true).2).advancePC
  let s5 := (put s4 10 (if idx < 128 then rel else 0)).advancePC
  let s6 := (s5.setPState (AddWithCarry64 idx (~~~64) true).2).advancePC
  let s7 := (put s6 9 (select base rel idx)).advancePC
  let s8 := (put s7 9 (select base rel idx >>> (idx.toNat % 64))).advancePC
  let s9 := (put s8 9 val).advancePC
  let post := s0.mem.write64 (addr a.out) val
  let s10 := (s9.setMem post).advancePC
  let s11 := (put s10 0 0).advancePC
  let f := s11.setPC (ret e)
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
  have in0 : get s0 0 + 0 = addr (a.view + 0) := by
    simp (config := {decide := true}) only [getNext, getPutOther, fromArg, addr, BitVec.ofNat_add]
    rfl
  have got0 : e.prog.evalInst (instrs)[0]! s0 = s1 := by
    have perm : s0.mem.canRead (get s0 0 + 0) 8 = true := by
      rw [in0]
      exact canRead8_of_canRead1 _ _ (fun _ hj => h.readPerm _ (.inl (addr_within_sub he.viewFit (by decide : 0 + 8 ≤ 16) hj)))
    rw [show instrs[0]! = readField 9 0 0 from rfl, loadField _ _ _ _ _ perm, in0,
      show s0.mem = e.state.mem from rfl, uintRead e ha]
    rfl
  have in1 : get s1 0 + 8 = addr (a.view + 8) := by
    simp (config := {decide := true}) only [s1, getNext, getPutOther, fromArg, addr, BitVec.ofNat_add]
    rfl
  have got1 : e.prog.evalInst (instrs)[1]! s1 = s2 := by
    have perm : s1.mem.canRead (get s1 0 + 8) 8 = true := by
      rw [in1]
      exact canRead8_of_canRead1 _ _ (fun _ hj => h.readPerm _ (.inl (addr_within_sub he.viewFit (by decide : 8 + 8 ≤ 16) hj)))
    rw [show instrs[1]! = readField 10 0 8 from rfl, loadField _ _ _ _ _ perm, in1,
      show s1.mem = e.state.mem from rfl, uintRead e ha]

  have in2 : get s2 1 + 0 = addr a.index := by
    simp (config := {decide := true}) only [s2, s1, getNext, getPutOther, indexArg]
    exact BitVec.add_zero _
  have got2 : e.prog.evalInst (instrs)[2]! s2 = s3 := by
    have perm : s2.mem.canRead (get s2 1 + 0) 8 = true := by
      rw [in2]
      exact canRead8_of_canRead1 _ _ (fun _ hj => h.readPerm _ (.inr (addr_within_sub he.indexFit (by decide : 0 + 8 ≤ 8) hj)))
    rw [show instrs[2]! = readField 11 1 0 from rfl, loadField _ _ _ _ _ perm, in2,
      show s2.mem = e.state.mem from rfl, uintRead e ha]
  have got3 : e.prog.evalInst (instrs)[3]! s3 = s4 := by
    change (s3.setPState (AddWithCarry64 (get s3 11) (~~~128) true).2).advancePC = _
    simp (config := {decide := true}) only [s4,s3,getNext,getPutSame]
  have got4 : e.prog.evalInst (instrs)[4]! s4 = s5 := by
    change e.prog.evalInst hiOrZero s4 = _
    rw [chooseHigh, show ConditionHolds .CC s4.pstate = decide (idx < 128) from condCC _ _]
    simp (config := {decide := true}) only [s5,s4,s3,s2,getPS,getNext,getPutOther,getPutSame,decide_eq_true_eq]
  have got5 : e.prog.evalInst (instrs)[5]! s5 = s6 := by
    change (s5.setPState (AddWithCarry64 (get s5 11) (~~~64) true).2).advancePC = _
    simp (config := {decide := true}) only [s6,s5,s4,s3,getPS,getNext,getPutSame,getPutOther]
  have got6 : e.prog.evalInst (instrs)[6]! s6 = s7 := by
    change e.prog.evalInst (chooseCC 9 9 10) s6 = _
    rw [selectCC, show ConditionHolds .CC s6.pstate = decide (idx < 64) from condCC _ _]
    simp (config := {decide := true}) only [s7,s6,s5,s4,s3,s2,s1,getPS,getNext,getPutSame,getPutOther,
      decide_eq_true_eq,select]
  have got7 : e.prog.evalInst (instrs)[7]! s7 = s8 := by
    change (put s7 9 (get s7 9 >>> ((get s7 11).toNat % 64))).advancePC = _
    simp (config := {decide := true}) only [s8,s7,s6,s5,s4,s3,getPS,getNext,getPutSame,getPutOther]
  have got8 : e.prog.evalInst (instrs)[8]! s8 = s9 := by
    change (put s8 9 (get s8 9 &&& 1)).advancePC = _
    simp (config := {decide := true}) only [s9,s8,getNext,getPutSame,val,pick,sample,idx,rel,base]
  have out9 : get s9 2 = addr a.out := by
    simp (config := {decide := true}) only [s9, s8, s7, s6, s5, s4, s3, s2, s1, getPS, getNext, getPutOther, outArg]
  have got9 : e.prog.evalInst (instrs)[9]! s9 = s10 := by
    have perm : s9.mem.canWrite (get s9 2) 8 = true := by
      rw [out9]
      exact canWrite8_of_canWrite1 _ _ (fun _ hj => (h.writePerm _ (addr_within_sub he.outFits (by decide : 0 + 8 ≤ 8) hj)).2)
    change e.prog.evalInst publish s9 = _
    rw [storeStep _ _ perm, out9]
    simp (config := {decide := true}) only [s10, s9, getNext, getPutSame, post]
    rfl
  have got10 : e.prog.evalInst (instrs)[10]! s10 = s11 := movZStep e.prog s10 0 0

  have saved (i : Nat) (lo : 18 ≤ i) (up : i ≤ 30) : get s11 i = get e.state i := by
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
    simp only [s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, getNext, getPS, getMem, s0,
      getPutOther _ _ _ _ hn0,
      getPutOther _ _ _ _ hn9,
      getPutOther _ _ _ _ hn10,
      getPutOther _ _ _ _ hn11,
      getPutOther _ _ _ _ hn12]

  have got11 : e.prog.evalInst (instrs)[11]! s11 = f := by
    change e.prog.evalInst retInst s11 = _
    rw [retStep, saved 30 (by decide) (by decide)]
    rfl

  have hmem : e.prog.CodeLoaded post := codeAfterStore hi he.outFits val h.dataApart h.loaded
  have obs0 : event (instrs)[0]! s0 = (footprint e a)[0]! := by
    exact Event.mk.injEq .. |>.mpr ⟨at0, rfl, congrArg (fun p => [DataAccess.mk false p 8]) in0, rfl⟩
  have obs1 : event (instrs)[1]! s1 = (footprint e a)[1]! := by
    exact Event.mk.injEq .. |>.mpr ⟨at1, rfl, congrArg (fun p => [DataAccess.mk false p 8]) in1, rfl⟩

  have obs2 : event (instrs)[2]! s2 = (footprint e a)[2]! := by
    exact Event.mk.injEq .. |>.mpr ⟨at2, rfl, congrArg (fun p => [DataAccess.mk false p 8]) in2, rfl⟩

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

  have out9' : (evalAddrMode s9 (.Offset (r 2) 0)).1 = addr a.out := by
    change get s9 2 + 0 = addr a.out
    exact (BitVec.add_zero _).trans out9
  have obs9 : event (instrs)[9]! s9 = (footprint e a)[9]! := by
    exact Event.mk.injEq .. |>.mpr ⟨at9, rfl, congrArg (fun p => [DataAccess.mk true p 8]) out9', rfl⟩

  have obs10 : event (instrs)[10]! s10 = (footprint e a)[10]! := by
    exact congrArg (fun p => Event.mk p e.state.sp [] none) at10
  have obs11 : event (instrs)[11]! s11 = (footprint e a)[11]! := by
    exact congrArg (fun p => Event.mk p e.state.sp [] none) at11
  have w11 : DWalk e.prog e.mkEvent 0 s11 f [(footprint e a)[11]!] := by
    have one := DWalk.last (s := s11) (prog := e.prog) (mkEv := e.mkEvent) h.running
      (fetch (s := s11) (i := ⟨11, by decide⟩) hi hmem at11) (by rfl) (by rw [got11]; exact h.running)
    rw [got11, show e.mkEvent (instrs)[11]! s11 = _ from (congrFun (congrFun hi.mkEvent (instrs)[11]!) s11).trans obs11] at one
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
    (one (s := s10) (t := s11) (i := ⟨10, by decide⟩) hi hmem h.running at10 (by rfl) (by rfl) got10 obs10 _ _ w11))))))))))
  have hstatus : (get f 0).toNat = Status.OK := by
    simp only [f, getPc, s11, getNext, getPutSame _ 0 _ (by decide)]
    rfl
  have hv : val.toNat = room m a := rfl
  refine ⟨f, walk, ⟨⟨rfl, rfl, ?_, ?_⟩, rfl⟩, (result_iff he).mpr ⟨hstatus, ?_⟩, ?_⟩
  · intro i lo up
    change get f i = get e.state i
    rw [show f = s11.setPC (ret e) from rfl, getPc]
    exact saved i (Nat.le_trans (by decide : 18 ≤ 19) lo) (Nat.le_trans up (by decide : 29 ≤ 30))
  · change get f 18 = get e.state 18
    rw [show f = s11.setPC (ret e) from rfl, getPc]
    exact saved 18 (by decide) (by decide)
  · rw [← hv]
    exact ⟨val.isLt, readLE_write64 e.state.mem a.out val he.outFits⟩
  · intro p hp
    change (e.state.mem.write64 (addr a.out) val).read8 p = m p
    rw [read8_write64_outside _ _ he.outFits _ _ hp, h.memory]


private theorem canReadFootprint (e : Env) {m : Lantern.Reference.Memory} {a : Args}
    (he : Entry m a) (q : Lantern.Reference.Address) (hq : q ∈ dataBytes e false (footprint e a)) :
    Readable a q := by
  have h := (List.mem_filter.mp hq).1
  change q ∈ (DataAccess.mk false (addr (a.view + 0)) 8).addresses ++
    (DataAccess.mk false (addr (a.view + 8)) 8).addresses ++
    (DataAccess.mk false (addr a.index) 8).addresses ++ [] at h
  simp only [List.mem_append, List.not_mem_nil, or_false] at h
  rcases h with (h|h)|h
  · obtain ⟨j,hj,rfl⟩ := List.mem_map.mp h
    left;exact addr_within_sub he.viewFit (by decide : 0 + 8 ≤ 16) (List.mem_range.mp hj)
  · obtain ⟨j,hj,rfl⟩ := List.mem_map.mp h
    left;exact addr_within_sub he.viewFit (by decide : 8 + 8 ≤ 16) (List.mem_range.mp hj)
  · obtain ⟨j,hj,rfl⟩ := List.mem_map.mp h
    right;exact addr_within_sub he.indexFit (by decide : 0 + 8 ≤ 8) (List.mem_range.mp hj)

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
    fun _ _ h => h.elim, fun _ => rfl, ?_, ?_, Nat.le_refl 12, rfl⟩, retOk⟩
  · intro c hc
    exact (List.not_mem_nil hc).elim
  · change stackUse e (footprint e a) ≤ 0
    apply Nat.le_of_eq
    apply stackUse_eq_zero_of_sp
    intro ev hev
    simp only [footprint, List.mem_cons, List.not_mem_nil, or_false] at hev
    rcases hev with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> rfl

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

abbrev ControlTrace := Lantern.Reference.NodeSampled.ControlTrace machine controlExecution

theorem controlTrace : ControlTrace := by
  intro e₁ e₂ m₁ m₂ a f₁ f₂ pcs₁ pcs₂ he₁ he₂ ha₁ ha₂ hp _ ex₁ ex₂
  obtain ⟨_, hw₁, _⟩ := execution e₁ m₁ a he₁ ha₁
  obtain ⟨_, hw₂, _⟩ := execution e₂ m₂ a he₂ ha₂
  obtain ⟨t₁, hx₁, rfl⟩ := ex₁
  obtain ⟨t₂, hx₂, rfl⟩ := ex₂
  rw [(DWalk.unique hx₁ hw₁).2, (DWalk.unique hx₂ hw₂).2]
  simp only [footprint, pcAt, hp.1, hp.2.2.2.2.2.1]

private def sampleArgs : Args := ⟨0x2000038, 0x2000048, 0x2100000⟩
private def sampleBase : Lantern.Reference.Address := 0x37b040
private def sampleProg : Program := .ofWords sampleBase (words).toList
private def sampleData (q : Lantern.Reference.Address) : BitVec 8 :=
  if q = 0x2000038 then 0 else 0
private def sampleMem : Arm64.Memory := {
  cells := fun p => if sampleBase.toNat ≤ p.toNat ∧ p.toNat < sampleBase.toNat + 48 then
    some (some Perm.rx, (sampleProg).code[(p - sampleBase).toNat]!)
    else some (some Perm.rw, sampleData p)
}
private def sampleEnv : Env := {
  state := {
    pc := sampleBase
    sp := 0x3000000
    regs := ((RegFile.empty.write 0 (addr sampleArgs.view)).write 1 (addr sampleArgs.index)).write 2 (addr sampleArgs.out)
    mem := (sampleMem)
    status := .Running
  }
  prog := (sampleProg)
  base := sampleBase
  textBytes := 48
  calleeName := fun _ => ""
  mkEvent := event
  stackBytes := 0
  entryOffset := 0
}

private theorem sampleLoaded : (sampleProg).CodeLoaded (sampleMem) := by
  unfold Program.CodeLoaded
  refine ⟨by decide, by decide, ?_⟩
  intro i hi
  change i < 48 at hi
  have hp : (sampleBase + addr i).toNat = 0x37b040 + i := by
    rw [BitVec.toNat_add, BitVec.toNat_ofNat, show sampleBase.toNat = 0x37b040 from rfl,
      Nat.mod_eq_of_lt (by omega : i < 2 ^ 64), Nat.mod_eq_of_lt (by omega)]
  have hi' : (sampleBase + addr i - sampleBase).toNat = i := by
    rw [show sampleBase + addr i - sampleBase = addr i by bv_omega]
    rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]
  have hc : (sampleMem).cells (sampleBase + addr i) = some (some Perm.rx, (sampleProg).code[i]) := by
    simp only [sampleMem, hp, show sampleBase.toNat = 0x37b040 from rfl, hi']
    rw [ite_eq_left (by omega : 0x37b040 ≤ 0x37b040 + i ∧ 0x37b040 + i < 0x37b040 + 48),
      getElem!_pos (sampleProg).code i hi]
  change (sampleMem).read8 (sampleBase + addr i) = _ ∧ (sampleMem).perm (sampleBase + addr i) = some Perm.rx ∧
    (sampleMem).isLazyFree (sampleBase + addr i) = false
  simp [Arm64.Memory.read8, Arm64.Memory.perm, Arm64.Memory.isLazyFree, hc]
  exact ⟨rfl, rfl⟩

private theorem samplePerm (q : Lantern.Reference.Address) (hq : 0x37b040 + 48 ≤ q.toNat) :
    (sampleMem).canRead q 1 = true ∧ (sampleMem).canWrite q 1 = true := by
  have hc : (sampleMem).cells q = some (some Perm.rw, sampleData q) := by
    change (if 0x37b040 ≤ q.toNat ∧ q.toNat < 0x37b040 + 48 then _ else _) = _
    rw [ite_eq_right (by omega : ¬(0x37b040 ≤ q.toNat ∧ q.toNat < 0x37b040 + 48))]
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
      | 0 | 1 | 2 => rfl
      | _ + 3 => change _ < 3 at hi; omega
    · intro q hq
      change 0x3000000 - 0 ≤ q.toNat ∧ q.toNat < 0x3000000 at hq
      omega
    · intro q hq h
      change 0x2100000 ≤ q.toNat ∧ q.toNat < 0x2100000 + 8 at hq
      change 0x37b040 ≤ q.toNat ∧ q.toNat < 0x37b040 + 48 at h
      omega
    · intro q hq
      change 0x3000000 - 0 ≤ q.toNat ∧ q.toNat < 0x3000000 at hq
      omega
    · intro q hq
      change (0x2000038 ≤ q.toNat ∧ q.toNat < 0x2000038 + 16) ∨ (0x2000048 ≤ q.toNat ∧ q.toNat < 0x2000048 + 8) at hq
      exact ((samplePerm) q (by omega)).1
    · intro q hq
      change 0x2100000 ≤ q.toNat ∧ q.toNat < 0x2100000 + 8 at hq
      exact (samplePerm) q (by omega)

end Lantern.ARM64.lantern_node_sampled
