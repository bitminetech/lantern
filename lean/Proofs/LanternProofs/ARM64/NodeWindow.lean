import LanternProofs.ARM64.lantern_seen_size.Execution
import LanternReference.NodeWindow
import LanternModels.ARM64.lantern_node_windowImage
import LanternProofs.ARM64.lantern_app_store_slot.Loop

namespace Lantern.ARM64.NodeWindow

open Arm64 Lantern.Contract Lantern.Models Lantern.Models.ARM64
open Lantern.Reference Lantern.Reference.NodeWindow
open Lantern.Proofs.ARM64.Contract Lantern.Proofs.ARM64.Helpers Lantern.Proofs.ARM64.Helpers.Mem
open Lantern.Proofs.ARM64.lantern_app_store_slot
  (r get put load movZ regOp retInst event loadStep movZStep immOp subResult cmpStep subC subZ retStep
    getPutSame getPutOther getNext getPc pcAt advancePcAt)

set_option linter.unusedSimpArgs false
set_option maxHeartbeats 1200000

abbrev stepBound (_ : Lantern.Reference.Memory) (_ : Args) : Nat := 11


open Lantern.Proofs.ARM64.lantern_seen_size (lsr lsrStep)

def words (p : Preset) := match p with
  | .mainnet => lantern_node_window.words0
  | .minimal => lantern_node_window.words1

private def readField (dst base : Nat) (off : BitVec 64) : Instr :=
  .ldr .W64 .X64 false (r dst) (.Offset (r base) off)

private def publish : Instr := .str .X64 (r 9) (.Offset (r 3) 0)

private def choose (src : Reg) : Instr := .condSelect .W64 .CSEL (r 9) (r 9) src .CS

def instrs (p : Preset) : Array Instr :=
  #[readField 9 0 0, readField 10 1 0, readField 11 2 0,
    lsr 9 9 (amount p), regOp .SUBS (r 9) (r 9) (r 10), choose .xzr,
    regOp .SUBS .xzr (r 9) (r 11), choose (r 11),publish,movZ 0 0,retInst]

theorem decoded (p : Preset) (i : Fin 11) : decode (words p)[i.val]! = some (instrs p)[i.val]! := by
  cases p <;> decide +revert

def program (e : Env) (p : Preset) : Program := .ofWords e.base (words p).toList

structure Image (e : Env) (p : Preset) : Prop where
  offset : e.entryOffset = 0
  size : e.textBytes = 44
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
    (placed : e.prog.CodeLoaded s.mem) {i : Fin 11} (pc : s.pc = pcAt e i.val) :
    e.prog.fetchMem s.mem s.pc = some (instrs p)[i.val]! := by
  rw [h.prog] at placed ⊢
  rw [pc, pcAt, program, fetch_word_at _ _ _ placed ⟨i.val, by cases p <;> exact i.isLt⟩]
  have ix : i.val < (words p).size := by cases p <;> exact i.isLt
  simpa only [getElem!_pos (words p) i.val ix] using decoded p i

private theorem loadField (p : Program) (s : State) (dst base : Nat) (off : BitVec 64)
    (hc : s.mem.canRead (get s base + off) 8 = true) :
    p.evalInst (readField dst base off) s =
      (put s dst (s.mem.read64 (get s base + off))).advancePC := by
  change s.mem.canRead (s.readReg64 (.gpr (BitVec.ofNat 5 base)) + off) 8 = true at hc
  simp [Program.evalInst, execInstWithSvc, readField, execLdr, checkAddrSPAligned, checkRegSPAligned,
    evalAddrMode, AddrMode.baseReg, MemWidth.bytes, Memory.readSized, argReg, hc]
  <;> rfl

private theorem getPS (s : State) (p : PState) (i : Nat) : get (s.setPState p) i = get s i := rfl

private theorem storeStep (p : Program) (s : State)
    (hc : s.mem.canWrite (get s 3) 8 = true) :
    p.evalInst publish s = (s.setMem (s.mem.write64 (get s 3) (get s 9))).advancePC := by
  change s.mem.canWrite (s.readReg64 (.gpr 3#5)) 8 = true at hc
  simp [Program.evalInst, publish, execInstWithSvc, execStr, checkAddrSPAligned, checkRegSPAligned,
    evalAddrMode, AddrMode.baseReg, MemWidth.bytes, Memory.writeSized, argReg, hc]
  rfl

private theorem codeAfterStore {e : Env} {p : Preset} (h : Image e p) {mem : Arm64.Memory} {out : Nat}
    (hf : Fits out 8) (v : BitVec 64) (apart : ∀ p, Within out 8 p → ¬image e p)
    (hc : e.prog.CodeLoaded mem) : e.prog.CodeLoaded (mem.write64 (addr out) v) := by
  rw [Program.CodeLoaded] at hc ⊢
  obtain ⟨hal, hfit, hcells⟩ := hc
  refine ⟨hal, hfit, fun i hi => ?_⟩
  obtain ⟨hread, hp, hl⟩ := hcells i hi
  have hsize : e.prog.code.length = 44 := by
    rw [h.prog, program, ofWords_code_length]
    cases p <;> decide
  have hbase : e.prog.base = e.base := by rw [h.prog, program]; rfl
  have hout : ¬Within out 8 (e.prog.base + addr i) := fun hw => by
    apply apart _ hw
    rw [hbase, hsize] at hfit
    have hi' : i < 44 := hsize ▸ hi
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
  [rd 0 a.slot,rd 1 a.epochs,rd 2 a.activation,quiet 3,quiet 4,quiet 5,quiet 6,quiet 7,
   ⟨pcAt e 8,e.state.sp,[⟨true,addr a.out,8⟩],none⟩,quiet 9,quiet 10]

private theorem uintRead (e : Env) {m : Lantern.Reference.Memory} {a : Args}
    (ha : admitted e m a) (p : Nat) : e.state.mem.read64 (addr p) = addr (u64At m p) := by
  apply BitVec.eq_of_toNat_eq
  rw [read64_toNat_eq_u64At _ _ ha.2.memory, BitVec.toNat_ofNat,
    Nat.mod_eq_of_lt (SeenSize.u64At_lt m p)]


private abbrev Fragment (e : Env) (s t : State) (ev : Event) : Prop :=
  ∀ f events, DWalk e.prog e.mkEvent 0 t f events → DWalk e.prog e.mkEvent 0 s f (ev :: events)

private theorem one {e : Env} {s t : State} {ev : Event} {i : Fin 11}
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

theorem execution (e : Env) (m : Lantern.Reference.Memory) (a : Args)
    (he : Entry m a) (ha : admitted e m a) :
    ∃ f, DWalk e.prog e.mkEvent 0 e.state f (footprint e a) ∧ (machine).returned e f ∧
      spec.result m a (get f 0).toNat f.mem.read8 ∧
      (∀ p, ¬spec.writable m a p → f.mem.read8 p = m p) := by
  have hi := ha.1
  have h := ha.2
  let s0 := e.state
  have slotArg : get s0 0 = addr a.slot := h.argRegs 0 (by simp [argsList])
  have epochsArg : get s0 1 = addr a.epochs := h.argRegs 1 (by simp [argsList])
  have activationArg : get s0 2 = addr a.activation := h.argRegs 2 (by simp [argsList])
  have outArg : get s0 3 = addr a.out := h.argRegs 3 (by simp [argsList])

  let key := addr (u64At m a.slot)
  let len := addr (u64At m a.epochs)
  let fork := addr (u64At m a.activation)
  let epochVal := shifted m a
  let diff := epochVal - len
  let cutoff := sat epochVal len
  let val := larger cutoff fork
  let s1 := (put s0 9 key).advancePC
  let s2 := (put s1 10 len).advancePC
  let s3 := (put s2 11 fork).advancePC
  let s4 := (put s3 9 epochVal).advancePC
  let s5 := ((put s4 9 diff).setPState (AddWithCarry64 epochVal (~~~len) true).2).advancePC
  let s6 := (put s5 9 cutoff).advancePC
  let s7 := (s6.setPState (AddWithCarry64 cutoff (~~~fork) true).2).advancePC
  let s8 := (put s7 9 val).advancePC
  let post := s0.mem.write64 (addr a.out) val
  let s9 := (s8.setMem post).advancePC
  let s10 := (put s9 0 0).advancePC
  let f := s10.setPC (ret e)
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
  have in0 : get s0 0 + 0 = addr (a.slot + 0) := by
    simp (config := {decide := true}) only [getPS, getNext, getPutOther, slotArg, addr, BitVec.ofNat_add]
    <;> rfl
  have got0 : e.prog.evalInst (instrs a.preset)[0]! s0 = s1 := by
    have perm : s0.mem.canRead (get s0 0 + 0) 8 = true := by
      rw [in0]
      exact canRead8_of_canRead1 _ _ (fun _ hj => h.readPerm _ (Or.inl (addr_within_sub he.slotFits (by decide : 0 + 8 ≤ 8) hj)))
    rw [show (instrs a.preset)[0]! = readField 9 0 0 from rfl, loadField _ _ _ _ _ perm, in0,
      show s0.mem = e.state.mem from rfl, uintRead e ha]
    <;> rfl
  have in1 : get s1 1 + 0 = addr (a.epochs + 0) := by
    simp (config := {decide := true}) only [s1, getPS, getNext, getPutOther, epochsArg, addr, BitVec.ofNat_add]
    <;> rfl
  have got1 : e.prog.evalInst (instrs a.preset)[1]! s1 = s2 := by
    have perm : s1.mem.canRead (get s1 1 + 0) 8 = true := by
      rw [in1]
      exact canRead8_of_canRead1 _ _ (fun _ hj => h.readPerm _ (Or.inr (Or.inl (addr_within_sub he.epochsFits (by decide : 0 + 8 ≤ 8) hj))))
    rw [show (instrs a.preset)[1]! = readField 10 1 0 from rfl, loadField _ _ _ _ _ perm, in1,
      show s1.mem = e.state.mem from rfl, uintRead e ha]
    <;> rfl
  have in2 : get s2 2 + 0 = addr (a.activation + 0) := by
    simp (config := {decide := true}) only [s2, s1, getPS, getNext, getPutOther, activationArg, addr, BitVec.ofNat_add]
    <;> rfl
  have got2 : e.prog.evalInst (instrs a.preset)[2]! s2 = s3 := by
    have perm : s2.mem.canRead (get s2 2 + 0) 8 = true := by
      rw [in2]
      exact canRead8_of_canRead1 _ _ (fun _ hj => h.readPerm _ (Or.inr (Or.inr (addr_within_sub he.activationFits (by decide : 0 + 8 ≤ 8) hj))))
    rw [show (instrs a.preset)[2]! = readField 11 2 0 from rfl, loadField _ _ _ _ _ perm, in2,
      show s2.mem = e.state.mem from rfl, uintRead e ha]
    <;> rfl

  have got3 : e.prog.evalInst (instrs a.preset)[3]! s3 = s4 := by
    change e.prog.evalInst (lsr 9 9 (amount a.preset)) s3 = _
    rw [lsrStep _ _ _ _ _ (by cases a.preset <;> decide)]
    change (put s3 9 (get s3 9 >>> amount a.preset)).advancePC = _
    simp (config := {decide := true}) only [s4,s3,s2,s1,getNext,getPutOther,getPutSame]
    rfl
  have got4 : e.prog.evalInst (instrs a.preset)[4]! s4 = s5 := by
    have x : get s4 9 = epochVal := by simp (config := {decide := true}) only [s4,getNext,getPutSame]
    have y : get s4 10 = len := by simp (config := {decide := true}) only [s4,s3,s2,getNext,getPutOther,getPutSame]
    have step (s : State) : e.prog.evalInst (regOp .SUBS (r 9) (r 9) (r 10)) s =
        ((put s 9 (get s 9 - get s 10)).setPState (AddWithCarry64 (get s 9) (~~~get s 10) true).2).advancePC := by
      simp [Program.evalInst,execInstWithSvc,evalAddSub,shiftVal,shift64,State.readReg,State.writeReg,subResult]
    change e.prog.evalInst (regOp .SUBS (r 9) (r 9) (r 10)) s4 = _
    rw [step,x,y]
  have sel (x y z : BitVec 64) :
      (if ConditionHolds .CS (AddWithCarry64 x (~~~y) true).2 then z else y) =
        (if x.toNat < y.toNat then y else z) := by
    simp only [ConditionHolds,subC,decide_eq_true_eq]
    split <;> split <;> first | rfl | omega
  have got5 : e.prog.evalInst (instrs a.preset)[5]! s5 = s6 := by
    have x : get s5 9 = diff := by simp (config := {decide := true}) only [s5,getNext,getPS,getPutSame]
    change (put s5 9 (if ConditionHolds .CS (AddWithCarry64 epochVal (~~~len) true).2 then get s5 9 else 0)).advancePC = _
    rw [x]
    simp only [s6,cutoff,sat,ConditionHolds,subC,decide_eq_true_eq]
    split <;> split <;> first | rfl | omega
  have got6 : e.prog.evalInst (instrs a.preset)[6]! s6 = s7 := by
    change e.prog.evalInst (regOp .SUBS .xzr (r 9) (r 11)) s6 = _
    rw [cmpStep]
    simp (config := {decide := true}) only [s7,s6,s5,s4,s3,getNext,getPS,getPutOther,getPutSame]
  have got7 : e.prog.evalInst (instrs a.preset)[7]! s7 = s8 := by
    have x : get s7 9 = cutoff := by simp (config := {decide := true}) only [s7,s6,getNext,getPS,getPutSame]
    have y : get s7 11 = fork := by simp (config := {decide := true}) only [s7,s6,s5,s4,s3,getNext,getPS,getPutOther,getPutSame]
    change (put s7 9 (if ConditionHolds .CS (AddWithCarry64 cutoff (~~~fork) true).2 then get s7 9 else get s7 11)).advancePC = _
    rw [x,y,sel];rfl

  have out8 : get s8 3 = addr a.out := by
    simp (config := {decide := true}) only [s8, s7, s6, s5, s4, s3, s2, s1, getNext, getPS, getPutOther, outArg]
  have got8 : e.prog.evalInst (instrs a.preset)[8]! s8 = s9 := by
    have perm : s8.mem.canWrite (get s8 3) 8 = true := by
      rw [out8]
      exact canWrite8_of_canWrite1 _ _ (fun _ hj => (h.writePerm _ (addr_within_sub he.outFits (by decide : 0 + 8 ≤ 8) hj)).2)
    change e.prog.evalInst publish s8 = _
    rw [storeStep _ _ perm, out8]
    simp (config := {decide := true}) only [s9, s8, getNext, getPutSame, post]
    rfl
  have got9 : e.prog.evalInst (instrs a.preset)[9]! s9 = s10 := movZStep e.prog s9 0 0
  have saved (i : Nat) (lo : 18 ≤ i) (up : i ≤ 30) : get s10 i = get e.state i := by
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
    have getMem (s : State) (m : Arm64.Memory) (j : Nat) : get (s.setMem m) j = get s j := rfl
    simp only [s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, getNext, getPutOther _ _ _ _ hn0,
      getPutOther _ _ _ _ hn9, getPutOther _ _ _ _ hn10, getPutOther _ _ _ _ hn11, getPS, getMem, s0]
  have got10 : e.prog.evalInst (instrs a.preset)[10]! s10 = f := by
    change e.prog.evalInst retInst s10 = _
    rw [retStep, saved 30 (by decide) (by decide)]
    rfl
  have hmem : e.prog.CodeLoaded post := codeAfterStore hi he.outFits val h.dataApart h.loaded
  have obs0 : event (instrs a.preset)[0]! s0 = (footprint e a)[0]! := by
    exact Event.mk.injEq .. |>.mpr ⟨at0, rfl, congrArg (fun p => [DataAccess.mk false p 8]) in0, rfl⟩
  have obs1 : event (instrs a.preset)[1]! s1 = (footprint e a)[1]! := by
    exact Event.mk.injEq .. |>.mpr ⟨at1, rfl, congrArg (fun p => [DataAccess.mk false p 8]) in1, rfl⟩
  have obs2 : event (instrs a.preset)[2]! s2 = (footprint e a)[2]! := by
    exact Event.mk.injEq .. |>.mpr ⟨at2, rfl, congrArg (fun p => [DataAccess.mk false p 8]) in2, rfl⟩
  have obs3 : event (instrs a.preset)[3]! s3 = (footprint e a)[3]! := by
    exact congrArg (fun p => Event.mk p e.state.sp [] none) at3
  have obs4 : event (instrs a.preset)[4]! s4 = (footprint e a)[4]! := by
    exact congrArg (fun p => Event.mk p e.state.sp [] none) at4
  have obs5 : event (instrs a.preset)[5]! s5 = (footprint e a)[5]! := by
    exact congrArg (fun p => Event.mk p e.state.sp [] none) at5
  have obs6 : event (instrs a.preset)[6]! s6 = (footprint e a)[6]! := by
    exact congrArg (fun p => Event.mk p e.state.sp [] none) at6
  have obs7 : event (instrs a.preset)[7]! s7 = (footprint e a)[7]! := by
    exact congrArg (fun p => Event.mk p e.state.sp [] none) at7
  have out8' : (evalAddrMode s8 (.Offset (r 3) 0)).1 = addr a.out := by
    change get s8 3 + 0 = addr a.out
    exact (BitVec.add_zero _).trans out8
  have obs8 : event (instrs a.preset)[8]! s8 = (footprint e a)[8]! := by
    exact Event.mk.injEq .. |>.mpr ⟨at8, rfl, congrArg (fun p => [DataAccess.mk true p 8]) out8', rfl⟩
  have obs9 : event (instrs a.preset)[9]! s9 = (footprint e a)[9]! := by
    exact congrArg (fun p => Event.mk p e.state.sp [] none) at9
  have obs10 : event (instrs a.preset)[10]! s10 = (footprint e a)[10]! := by
    exact congrArg (fun p => Event.mk p e.state.sp [] none) at10
  have w10 : DWalk e.prog e.mkEvent 0 s10 f [(footprint e a)[10]!] := by
    have one := DWalk.last (s := s10) (prog := e.prog) (mkEv := e.mkEvent) h.running
      (fetch (s := s10) (i := ⟨10, by decide⟩) hi hmem at10) (by rfl) (by rw [got10]; exact h.running)
    rw [got10, show e.mkEvent (instrs a.preset)[10]! s10 = _ from (congrFun (congrFun hi.mkEvent (instrs a.preset)[10]!) s10).trans obs10] at one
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
    (one (s := s9) (t := s10) (i := ⟨9, by decide⟩) hi hmem h.running at9 (by rfl) (by rfl) got9 obs9 _ _ w10)))))))))
  have hstatus : (get f 0).toNat = Status.OK := by
    simp only [f, getPc, s10, getNext, getPutSame _ 0 _ (by decide)]
    rfl
  have hv : val.toNat = room m a := pick_nat m a
  refine ⟨f, walk, ⟨⟨rfl, rfl, ?_, ?_⟩, rfl⟩, result_iff.mpr ⟨hstatus, ?_⟩, ?_⟩
  · intro i lo up
    change get f i = get e.state i
    rw [show f = s10.setPC (ret e) from rfl, getPc]
    exact saved i (Nat.le_trans (by decide : 18 ≤ 19) lo) (Nat.le_trans up (by decide : 29 ≤ 30))
  · change get f 18 = get e.state 18
    rw [show f = s10.setPC (ret e) from rfl, getPc]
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
  change q ∈ (DataAccess.mk false (addr (a.slot + 0)) 8).addresses ++
    (DataAccess.mk false (addr (a.epochs + 0)) 8).addresses ++
    (DataAccess.mk false (addr (a.activation + 0)) 8).addresses ++ [] at h
  simp only [List.mem_append, List.not_mem_nil, or_false] at h
  rcases h with (h|h)|h
  · obtain ⟨j,hj,rfl⟩ := List.mem_map.mp h
    exact Or.inl (addr_within_sub he.slotFits (by decide : 0 + 8 ≤ 8) (List.mem_range.mp hj))
  · obtain ⟨j,hj,rfl⟩ := List.mem_map.mp h
    exact Or.inr (Or.inl (addr_within_sub he.epochsFits (by decide : 0 + 8 ≤ 8) (List.mem_range.mp hj)))
  · obtain ⟨j,hj,rfl⟩ := List.mem_map.mp h
    exact Or.inr (Or.inr (addr_within_sub he.activationFits (by decide : 0 + 8 ≤ 8) (List.mem_range.mp hj)))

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
    fun _ _ h => h.elim, fun _ => rfl, ?_, ?_, Nat.le_refl 11, rfl⟩, retOk⟩
  · intro c hc
    exact (List.not_mem_nil hc).elim
  · change stackUse e (footprint e a) ≤ 0
    apply Nat.le_of_eq
    apply stackUse_eq_zero_of_sp
    intro ev hev
    simp only [footprint, List.mem_cons, List.not_mem_nil, or_false] at hev
    rcases hev with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> rfl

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

abbrev ControlTrace := Lantern.Reference.NodeWindow.ControlTrace machine controlExecution

theorem controlTrace : ControlTrace := by
  intro e₁ e₂ m₁ m₂ a f₁ f₂ pcs₁ pcs₂ he₁ he₂ ha₁ ha₂ hp _ ex₁ ex₂
  obtain ⟨_, hw₁, _⟩ := execution e₁ m₁ a he₁ ha₁
  obtain ⟨_, hw₂, _⟩ := execution e₂ m₂ a he₂ ha₂
  obtain ⟨t₁, hx₁, rfl⟩ := ex₁
  obtain ⟨t₂, hx₂, rfl⟩ := ex₂
  rw [(DWalk.unique hx₁ hw₁).2, (DWalk.unique hx₂ hw₂).2]
  simp only [footprint, pcAt, hp.1, hp.2.2.2.2.2.1]

private def sampleArgs : Args := ⟨.mainnet, 0x2000038, 0x2000080, 0x20000c0, 0x2100000⟩
private def sampleBase : Lantern.Reference.Address := 0x37b040
private def sampleProg : Program := .ofWords sampleBase (words .mainnet).toList
private def sampleData (q : Lantern.Reference.Address) : BitVec 8 :=
  if q = 0x2000038 then 88 else 0
private def sampleMem : Arm64.Memory := {
  cells := fun p => if sampleBase.toNat ≤ p.toNat ∧ p.toNat < sampleBase.toNat + 44 then
    some (some Perm.rx, (sampleProg).code[(p - sampleBase).toNat]!)
    else some (some Perm.rw, sampleData p)
}
private def sampleEnv : Env := {
  state := {
    pc := sampleBase
    sp := 0x3000000
    regs := (((RegFile.empty.write 0 (addr sampleArgs.slot)).write 1 (addr sampleArgs.epochs)).write 2 (addr sampleArgs.activation)).write 3 (addr sampleArgs.out)
    mem := (sampleMem)
    status := .Running
  }
  prog := (sampleProg)
  base := sampleBase
  textBytes := 44
  calleeName := fun _ => ""
  mkEvent := event
  stackBytes := 0
  entryOffset := 0
}

private theorem sampleLoaded : (sampleProg).CodeLoaded (sampleMem) := by
  unfold Program.CodeLoaded
  refine ⟨by decide, by decide, ?_⟩
  intro i hi
  change i < 44 at hi
  have hp : (sampleBase + addr i).toNat = 0x37b040 + i := by
    rw [BitVec.toNat_add, BitVec.toNat_ofNat, show sampleBase.toNat = 0x37b040 from rfl,
      Nat.mod_eq_of_lt (by omega : i < 2 ^ 64), Nat.mod_eq_of_lt (by omega)]
  have hi' : (sampleBase + addr i - sampleBase).toNat = i := by
    rw [show sampleBase + addr i - sampleBase = addr i by bv_omega]
    rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]
  have hc : (sampleMem).cells (sampleBase + addr i) = some (some Perm.rx, (sampleProg).code[i]) := by
    simp only [sampleMem, hp, show sampleBase.toNat = 0x37b040 from rfl, hi']
    rw [ite_eq_left (by omega : 0x37b040 ≤ 0x37b040 + i ∧ 0x37b040 + i < 0x37b040 + 44),
      getElem!_pos (sampleProg).code i hi]
  change (sampleMem).read8 (sampleBase + addr i) = _ ∧ (sampleMem).perm (sampleBase + addr i) = some Perm.rx ∧
    (sampleMem).isLazyFree (sampleBase + addr i) = false
  simp [Arm64.Memory.read8, Arm64.Memory.perm, Arm64.Memory.isLazyFree, hc] <;> exact ⟨rfl, rfl⟩

private theorem samplePerm (q : Lantern.Reference.Address) (hq : 0x37b040 + 44 ≤ q.toNat) :
    (sampleMem).canRead q 1 = true ∧ (sampleMem).canWrite q 1 = true := by
  have hc : (sampleMem).cells q = some (some Perm.rw, sampleData q) := by
    change (if 0x37b040 ≤ q.toNat ∧ q.toNat < 0x37b040 + 44 then _ else _) = _
    rw [ite_eq_right (by omega : ¬(0x37b040 ≤ q.toNat ∧ q.toNat < 0x37b040 + 44))]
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
      | 0 | 1 | 2 | 3 => rfl
      | _ + 4 => change _ < 4 at hi; omega
    · intro q hq
      change 0x3000000 - 0 ≤ q.toNat ∧ q.toNat < 0x3000000 at hq
      omega
    · intro q hq h
      change 0x2100000 ≤ q.toNat ∧ q.toNat < 0x2100000 + 8 at hq
      change 0x37b040 ≤ q.toNat ∧ q.toNat < 0x37b040 + 44 at h
      omega
    · intro q hq
      change 0x3000000 - 0 ≤ q.toNat ∧ q.toNat < 0x3000000 at hq
      omega
    · intro q hq
      change Within 0x2000038 8 q ∨ Within 0x2000080 8 q ∨ Within 0x20000c0 8 q at hq
      unfold Within at hq
      exact ((samplePerm) q (by omega)).1
    · intro q hq
      change 0x2100000 ≤ q.toNat ∧ q.toNat < 0x2100000 + 8 at hq
      exact (samplePerm) q (by omega)

end Lantern.ARM64.NodeWindow
