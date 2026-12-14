import LanternModels.ARM64.lantern_node_eth1_reachImage
import LanternProofs.NodeEth1Reach.Arithmetic
import LanternProofs.ARM64.lantern_store_size.Execution
import LanternProofs.ARM64.lantern_app_store_slot.Loop

namespace Lantern.ARM64.lantern_node_eth1_reach

open Arm64 Lantern.Contract Lantern.Models Lantern.Models.ARM64
open Lantern.Reference Lantern.Reference.NodeEth1Reach
open Lantern.Proofs.ARM64.Contract Lantern.Proofs.ARM64.Helpers Lantern.Proofs.ARM64.Helpers.Mem
open Lantern.Proofs.ARM64.lantern_app_store_slot
  (r get put load movZ regOp retInst event loadStep movZStep addRegStep retStep
    getPutSame getPutOther getNext getPc pcAt advancePcAt)

set_option linter.unusedSimpArgs false
set_option maxHeartbeats 1600000

abbrev stepBound (_ : Lantern.Reference.Memory) (_ : Args) : Nat := 12

open Lantern.Models.ARM64.lantern_node_eth1_reach Lantern.Proofs.NodeEth1Reach
open Lantern.Proofs.ARM64.lantern_store_size (zeroBranch)

private abbrev mulHigh : Instr := .dataProc3 .W64 .UMULH (r 11) (r 9) (r 10) .xzr
private abbrev mulLow : Instr := .dataProc3 .W64 .MADD (r 9) (r 9) (r 10) .xzr
private abbrev shift : Instr := .bitfield .W64 .UBFM (r 10) (r 9) 63 63
private abbrev combine : Instr := .logicalShift .W64 .ORR (r 11) (r 11) (r 10) .LSL 0
private abbrev publish : Instr := .str .X64 (r 9) (.Offset (r 1) 0)
private abbrev branch : Instr := .cbz .W64 true (r 11) 16

def instrs : Array Instr :=
  #[load 9 0, load 10 8, mulHigh, mulLow, shift, combine, movZ 0 4, branch,
    regOp .ADD (r 9) (r 9) (r 9), publish, movZ 0 0, retInst]

theorem decoded (i : Fin 12) : decode words0[i.val]! = some instrs[i.val]! := by decide +revert

def program (e : Env) : Program := .ofWords e.base words0.toList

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
    e.prog.fetchMem s.mem s.pc = some instrs[i.val]! := by
  rw [h.prog] at placed ⊢
  rw [pc, pcAt, program, fetch_word_at _ _ _ placed ⟨i.val, i.isLt⟩]
  have ix : i.val < words0.size := i.isLt
  simpa only [getElem!_pos words0 i.val ix] using decoded i

theorem highStep (p : Program) (s : State) :
    p.evalInst mulHigh s = (put s 11
      ((((get s 9).zeroExtend 128 * (get s 10).zeroExtend 128) >>> 64).truncate 64)).advancePC := by
  simp [Program.evalInst, execInstWithSvc]
  rfl

theorem lowStep (p : Program) (s : State) :
    p.evalInst mulLow s = (put s 9 (get s 9 * get s 10)).advancePC := by
  simp [Program.evalInst, execInstWithSvc, State.readReg64]
  rfl

private theorem shiftStep (p : Program) (s : State) :
    p.evalInst shift s = (put s 10 (get s 9 >>> (63 : Nat))).advancePC := rfl

private theorem combineStep (p : Program) (s : State) :
    p.evalInst combine s = (put s 11 (get s 11 ||| get s 10)).advancePC := by
  simp [Program.evalInst, execInstWithSvc, shiftVal, shift64, evalLogical, State.readReg, State.writeReg]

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

def atStep (e : Env) (a : Args) (i : Nat) : Event :=
  ⟨pcAt e i, e.state.sp, match i with
    | 0 => [⟨false, addr a.view, 8⟩]
    | 1 => [⟨false, addr (a.view + 8), 8⟩]
    | 9 => [⟨true, addr a.out, 8⟩]
    | _ => [], none⟩

def footprint (e : Env) (m : Lantern.Reference.Memory) (a : Args) :=
  [0,1,2,3,4,5,6,7].map (atStep e a) ++
    (if seconds m a < 2 ^ 64 then [8,9,10,11] else [11]).map (atStep e a)

private theorem entryRead {e : Env} {m : Lantern.Reference.Memory} {a : Args}
    (ha : admitted e m a) (he : Entry m a) {off : Nat} (hf : off + 8 ≤ viewBytes) :
    e.state.mem.canRead (addr (a.view + off)) 8 = true :=
  canRead8_of_canRead1 _ _ (fun _ hj => ha.2.readPerm _ (addr_within_sub he.viewFit hf hj))

private theorem uintRead (e : Env) {m : Lantern.Reference.Memory} {a : Args}
    (ha : admitted e m a) (p : Nat) : e.state.mem.read64 (addr p) = addr (u64At m p) := by
  apply BitVec.eq_of_toNat_eq
  rw [read64_toNat_eq_u64At _ _ ha.2.memory, BitVec.toNat_ofNat,
    Nat.mod_eq_of_lt (SeenSize.u64At_lt m p)]


private abbrev Fragment (e : Env) (s t : State) (ev : Event) : Prop :=
  ∀ f events, DWalk e.prog e.mkEvent 0 t f events → DWalk e.prog e.mkEvent 0 s f (ev :: events)

private theorem one {e : Env} {s t : State} {ev : Event} {i : Fin 12}
    (hi : Image e) (hc : e.prog.CodeLoaded s.mem) (hr : s.status = .Running)
    (hp : s.pc = pcAt e i.val) (noRet : isReturn instrs[i.val]! = false)
    (noCall : isCall instrs[i.val]! = false)
    (step : e.prog.evalInst instrs[i.val]! s = t)
    (observed : event instrs[i.val]! s = ev) : Fragment e s t ev := by
  intro f events walk
  have hw := dwalk_flat_step (prog := e.prog) (mkEv := e.mkEvent) (t := f) (evs := events)
    hr (fetch hi hc hp) noRet noCall
  rw [step, show e.mkEvent instrs[i.val]! s = ev by rw [hi.mkEvent, observed]] at hw
  exact hw walk

theorem execution (e : Env) (m : Lantern.Reference.Memory) (a : Args)
    (he : Entry m a) (ha : admitted e m a) :
    ∃ f, DWalk e.prog e.mkEvent 0 e.state f (footprint e m a) ∧ machine.returned e f ∧
      result m a (get f 0).toNat f.mem.read8 ∧
      (∀ p, ¬spec.writable m a p → f.mem.read8 p = m p) := by
  have hi := ha.1
  have h := ha.2
  let s0 := e.state
  have fromArg : get s0 0 = addr a.view := h.argRegs 0 (by simp [argsList])
  have outArg : get s0 1 = addr a.out := h.argRegs 1 (by simp [argsList])
  let x := u64At m a.view
  let y := u64At m (a.view + 8)
  let high := addr (x * y / 2 ^ 64)
  let low := addr x * addr y
  let sign := low >>> (63 : Nat)
  let flag := high ||| sign
  let val := low + low
  have hx : x < 2 ^ 64 := SeenSize.u64At_lt _ _
  have hy : y < 2 ^ 64 := SeenSize.u64At_lt _ _
  have safe : flag = 0#64 ↔ seconds m a < 2 ^ 64 := large hx hy
  let s1 := (put s0 9 (addr x)).advancePC
  let s2 := (put s1 10 (addr y)).advancePC
  let s3 := (put s2 11 high).advancePC
  let s4 := (put s3 9 low).advancePC
  let s5 := (put s4 10 sign).advancePC
  let s6 := (put s5 11 flag).advancePC
  let s7 := (put s6 0 4).advancePC
  have at0 : s0.pc = pcAt e 0 := by simpa only [s0, pcAt, hi.offset] using h.pc
  have at1 : s1.pc = pcAt e 1 := advancePcAt at0
  have at2 : s2.pc = pcAt e 2 := advancePcAt at1
  have at3 : s3.pc = pcAt e 3 := advancePcAt at2
  have at4 : s4.pc = pcAt e 4 := advancePcAt at3
  have at5 : s5.pc = pcAt e 5 := advancePcAt at4
  have at6 : s6.pc = pcAt e 6 := advancePcAt at5
  have at7 : s7.pc = pcAt e 7 := advancePcAt at6
  have in0 : get s0 0 + 0 = addr a.view := (BitVec.add_zero _).trans fromArg
  have got0 : e.prog.evalInst instrs[0]! s0 = s1 := by
    have perm : s0.mem.canRead (get s0 0 + 0) 8 = true := by
      rw [in0]
      simpa only [Nat.add_zero] using entryRead ha he (off := 0) (by decide)
    rw [show instrs[0]! = load 9 0 from rfl, loadStep _ _ _ _ perm, in0,
      show s0.mem = e.state.mem from rfl, uintRead e ha]
  have in1 : get s1 0 + 8 = addr (a.view + 8) := by
    have hr : get s1 0 = addr a.view := (getPutOther s0 0 9 (addr x) (by decide)).trans fromArg
    rw [hr]
    change addr a.view + addr 8 = _
    rw [← BitVec.ofNat_add]
  have got1 : e.prog.evalInst instrs[1]! s1 = s2 := by
    have perm : s1.mem.canRead (get s1 0 + 8) 8 = true := by
      rw [in1]
      exact entryRead ha he (off := 8) (by decide)
    rw [show instrs[1]! = load 10 8 from rfl, loadStep _ _ _ _ perm, in1,
      show s1.mem = e.state.mem from rfl, uintRead e ha]
  have got2 : e.prog.evalInst instrs[2]! s2 = s3 := by
    change e.prog.evalInst mulHigh s2 = _
    rw [highStep]
    simp (config := {decide := true}) only [s3, s2, s1,
      getNext, getPutSame, getPutOther, highProduct hx hy, high, low, sign, flag]
  have got3 : e.prog.evalInst instrs[3]! s3 = s4 := by
    change e.prog.evalInst mulLow s3 = _
    rw [lowStep]
    simp (config := {decide := true}) only [s4, s3, s2, s1,
      getNext, getPutSame, getPutOther, highProduct hx hy, high, low, sign, flag]
  have got4 : e.prog.evalInst instrs[4]! s4 = s5 := by
    change e.prog.evalInst shift s4 = _
    rw [shiftStep]
    simp (config := {decide := true}) only [s5, s4, s3, s2, s1,
      getNext, getPutSame, getPutOther, highProduct hx hy, high, low, sign, flag]
  have got5 : e.prog.evalInst instrs[5]! s5 = s6 := by
    change e.prog.evalInst combine s5 = _
    rw [combineStep]
    simp (config := {decide := true}) only [s6, s5, s4, s3, s1,
      getNext, getPutSame, getPutOther, highProduct hx hy, high, low, sign, flag]
  have got6 : e.prog.evalInst instrs[6]! s6 = s7 := movZStep e.prog s6 0 4
  have flag7 : get s7 11 = flag := by
    simp (config := {decide := true}) only [s7, s6, getNext, getPutSame, getPutOther]
  have saved7 (i : Nat) (lo : 18 ≤ i) (up : i ≤ 30) : get s7 i = get e.state i := by
    have hn (j : Nat) (hj : j ≤ 11) : BitVec.ofNat 5 i ≠ BitVec.ofNat 5 j := by
      intro heq
      have hx := congrArg BitVec.toNat heq
      rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega : i < 2 ^ 5),
        BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega : j < 2 ^ 5)] at hx
      omega
    simp (config := {decide := true}) only [s7, s6, s5, s4, s3, s2, s1, s0,
      getNext, getPutOther _ _ _ _ (hn _ (by decide : 0 ≤ 11)),
      getPutOther _ _ _ _ (hn _ (by decide : 9 ≤ 11)), getPutOther _ _ _ _ (hn _ (by decide : 10 ≤ 11)),
      getPutOther _ _ _ _ (hn _ (by decide : 11 ≤ 11))]
  have obs0 : event instrs[0]! s0 = atStep e a 0 := by
    exact Event.mk.injEq .. |>.mpr ⟨at0, rfl, congrArg (fun p => [DataAccess.mk false p 8]) in0, rfl⟩
  have obs1 : event instrs[1]! s1 = atStep e a 1 := by
    exact Event.mk.injEq .. |>.mpr ⟨at1, rfl, congrArg (fun p => [DataAccess.mk false p 8]) in1, rfl⟩
  have obs2 : event instrs[2]! s2 = atStep e a 2 := by
    exact congrArg (fun p => Event.mk p e.state.sp [] none) at2
  have obs3 : event instrs[3]! s3 = atStep e a 3 := by
    exact congrArg (fun p => Event.mk p e.state.sp [] none) at3
  have obs4 : event instrs[4]! s4 = atStep e a 4 := by
    exact congrArg (fun p => Event.mk p e.state.sp [] none) at4
  have obs5 : event instrs[5]! s5 = atStep e a 5 := by
    exact congrArg (fun p => Event.mk p e.state.sp [] none) at5
  have obs6 : event instrs[6]! s6 = atStep e a 6 := by
    exact congrArg (fun p => Event.mk p e.state.sp [] none) at6
  have obs7 : event instrs[7]! s7 = atStep e a 7 := by
    exact congrArg (fun p => Event.mk p e.state.sp [] none) at7
  have pre (f : State) (events : List Event) (w : DWalk e.prog e.mkEvent 0 s7 f events) :
      DWalk e.prog e.mkEvent 0 s0 f ([0,1,2,3,4,5,6].map (atStep e a) ++ events) := by
    exact one (s := s0) (t := s1) (i := ⟨0, by decide⟩) hi h.loaded h.running at0 rfl rfl got0 obs0 _ _
      (one (s := s1) (t := s2) (i := ⟨1, by decide⟩) hi h.loaded h.running at1 rfl rfl got1 obs1 _ _
      (one (s := s2) (t := s3) (i := ⟨2, by decide⟩) hi h.loaded h.running at2 rfl rfl got2 obs2 _ _
      (one (s := s3) (t := s4) (i := ⟨3, by decide⟩) hi h.loaded h.running at3 rfl rfl got3 obs3 _ _
      (one (s := s4) (t := s5) (i := ⟨4, by decide⟩) hi h.loaded h.running at4 rfl rfl got4 obs4 _ _
      (one (s := s5) (t := s6) (i := ⟨5, by decide⟩) hi h.loaded h.running at5 rfl rfl got5 obs5 _ _
      (one (s := s6) (t := s7) (i := ⟨6, by decide⟩) hi h.loaded h.running at6 rfl rfl got6 obs6 _ _ w))))))
  by_cases ok : seconds m a < 2 ^ 64
  · let s8 := s7.setPC (pcAt e 8)
    let s9 := (put s8 9 val).advancePC
    let post := s0.mem.write64 (addr a.out) val
    let s10 := (s9.setMem post).advancePC
    let s11 := (put s10 0 0).advancePC
    have at8 : s8.pc = pcAt e 8 := rfl
    have at9 : s9.pc = pcAt e 9 := advancePcAt at8
    have at10 : s10.pc = pcAt e 10 := advancePcAt at9
    have at11 : s11.pc = pcAt e 11 := advancePcAt at10
    have got7 : e.prog.evalInst instrs[7]! s7 = s8 := by
      have hc : ((get s7 11 != 0#64) == true) = false := by rw [flag7, safe.mpr ok]; rfl
      change e.prog.evalInst branch s7 = _
      rw [zeroBranch e.prog s7 true 11 16 false hc, at7]
      simp only [Bool.false_eq_true, ite_false, s8]
      unfold pcAt
      rw [BitVec.add_assoc]
      rfl
    have got8 : e.prog.evalInst instrs[8]! s8 = s9 := by
      change e.prog.evalInst (regOp .ADD (r 9) (r 9) (r 9)) s8 = _
      rw [addRegStep]
      simp (config := {decide := true}) only [s9, s8, s7, s6, s5, s4, val,
        getNext, getPc, getPutSame, getPutOther]
    have out9 : get s9 1 = addr a.out := by
      simp (config := {decide := true}) only [s9, s8, s7, s6, s5, s4, s3, s2, s1,
        getNext, getPc, getPutOther, outArg]
    have got9 : e.prog.evalInst instrs[9]! s9 = s10 := by
      have perm : s9.mem.canWrite (get s9 1) 8 = true := by
        rw [out9]
        exact canWrite8_of_canWrite1 _ _ (fun _ hj =>
          (h.writePerm _ (addr_within_sub he.outFits (by decide : 0 + 8 ≤ 8) hj)).2)
      change e.prog.evalInst publish s9 = _
      rw [storeStep _ _ perm, out9, show get s9 9 = val from getPutSame s8 9 val (by decide)]
      rfl
    have got10 : e.prog.evalInst instrs[10]! s10 = s11 := movZStep e.prog s10 0 0
    have hmem : e.prog.CodeLoaded post := codeAfterStore hi he.outFits val h.dataApart h.loaded
    have saved (i : Nat) (lo : 18 ≤ i) (up : i ≤ 30) : get s11 i = get e.state i := by
      have hn (j : Nat) (hj : j ≤ 9) : BitVec.ofNat 5 i ≠ BitVec.ofNat 5 j := by
        intro heq
        have hx := congrArg BitVec.toNat heq
        rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega : i < 2 ^ 5),
          BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega : j < 2 ^ 5)] at hx
        omega
      have getMem (s : State) (mem : Arm64.Memory) (j : Nat) : get (s.setMem mem) j = get s j := rfl
      simp only [s11, s10, s9, s8, getNext, getMem, getPc, getPutOther _ _ _ _ (hn 0 (by decide)),
        getPutOther _ _ _ _ (hn 9 (by decide)), saved7 i lo up]
    have obs9 : event instrs[9]! s9 = atStep e a 9 := by
      have out9' : get s9 1 + 0 = addr a.out := (BitVec.add_zero _).trans out9
      exact Event.mk.injEq .. |>.mpr ⟨at9, rfl, congrArg (fun p => [DataAccess.mk true p 8]) out9', rfl⟩
    have obs8 : event instrs[8]! s8 = atStep e a 8 := by
      exact congrArg (fun p => Event.mk p e.state.sp [] none) at8
    have obs10 : event instrs[10]! s10 = atStep e a 10 := by
      exact congrArg (fun p => Event.mk p e.state.sp [] none) at10
    let f := s11.setPC (ret e)
    have got11 : e.prog.evalInst instrs[11]! s11 = f := by
      change e.prog.evalInst retInst s11 = _
      rw [retStep, saved 30 (by decide) (by decide)]
      rfl
    have obs11 : event instrs[11]! s11 = atStep e a 11 := by
      exact congrArg (fun p => Event.mk p e.state.sp [] none) at11
    have w11 : DWalk e.prog e.mkEvent 0 s11 f [atStep e a 11] := by
      have one := DWalk.last (s := s11) (prog := e.prog) (mkEv := e.mkEvent) h.running
        (fetch (s := s11) (i := ⟨11, by decide⟩) hi hmem at11) (by rfl) (by rw [got11]; exact h.running)
      rw [got11, show e.mkEvent instrs[11]! s11 = _ from (congrFun (congrFun hi.mkEvent instrs[11]!) s11).trans obs11] at one
      exact one
    have walk : DWalk e.prog e.mkEvent 0 e.state f (footprint e m a) := by
      rw [footprint, ite_eq_left ok]
      exact pre _ _ (one (s := s7) (t := s8) (i := ⟨7, by decide⟩) hi h.loaded h.running at7 rfl rfl got7 obs7 _ _
        (one (s := s8) (t := s9) (i := ⟨8, by decide⟩) hi h.loaded h.running at8 rfl rfl got8 obs8 _ _
        (one (s := s9) (t := s10) (i := ⟨9, by decide⟩) hi h.loaded h.running at9 rfl rfl got9 obs9 _ _
        (one (s := s10) (t := s11) (i := ⟨10, by decide⟩) hi hmem h.running at10 rfl rfl got10 obs10 _ _ w11))))
    have hstatus : (get f 0).toNat = Status.OK := by
      simp only [f, getPc, s11, getNext, getPutSame _ 0 _ (by decide)]
      rfl
    have hv : val.toNat = seconds m a := by
      rw [show val = addr (seconds m a) from twice x y, exactWord ok]
    refine ⟨f, walk, ⟨⟨rfl, rfl, ?_, ?_⟩, rfl⟩, (result_ok (m' := f.mem.read8) (status := (get f 0).toNat) ok).mpr ⟨hstatus, ?_⟩, ?_⟩
    · intro i lo up
      exact saved i (by omega) (by omega)
    · exact saved 18 (by decide) (by decide)
    · rw [← hv]
      exact ⟨val.isLt, readLE_write64 e.state.mem a.out val he.outFits⟩
    · intro p hp
      change (e.state.mem.write64 (addr a.out) val).read8 p = m p
      rw [read8_write64_outside _ _ he.outFits _ _ hp, h.memory]
  · let s11 := s7.setPC (pcAt e 11)
    have at11 : s11.pc = pcAt e 11 := rfl
    have got7 : e.prog.evalInst instrs[7]! s7 = s11 := by
      have hc : ((get s7 11 != 0#64) == true) = true := by
        rw [flag7]
        simp [safe, ok]
      change e.prog.evalInst branch s7 = _
      rw [zeroBranch e.prog s7 true 11 16 true hc, at7]
      simp only [ite_true, s11]
      unfold pcAt
      rw [BitVec.add_assoc]
      rfl
    have hmem : e.prog.CodeLoaded s11.mem := h.loaded
    have saved (i : Nat) (lo : 18 ≤ i) (up : i ≤ 30) : get s11 i = get e.state i := saved7 i lo up
    let f := s11.setPC (ret e)
    have got11 : e.prog.evalInst instrs[11]! s11 = f := by
      change e.prog.evalInst retInst s11 = _
      rw [retStep, saved 30 (by decide) (by decide)]
      rfl
    have obs11 : event instrs[11]! s11 = atStep e a 11 := by
      exact congrArg (fun p => Event.mk p e.state.sp [] none) at11
    have w11 : DWalk e.prog e.mkEvent 0 s11 f [atStep e a 11] := by
      have one := DWalk.last (s := s11) (prog := e.prog) (mkEv := e.mkEvent) h.running
        (fetch (s := s11) (i := ⟨11, by decide⟩) hi hmem at11) (by rfl) (by rw [got11]; exact h.running)
      rw [got11, show e.mkEvent instrs[11]! s11 = _ from (congrFun (congrFun hi.mkEvent instrs[11]!) s11).trans obs11] at one
      exact one
    have walk : DWalk e.prog e.mkEvent 0 e.state f (footprint e m a) := by
      rw [footprint, ite_eq_right ok]
      exact pre _ _ (one (s := s7) (t := s11) (i := ⟨7, by decide⟩) hi h.loaded h.running at7 rfl rfl got7 obs7 _ _ w11)
    have hstatus : (get f 0).toNat = Status.INVALID_OVERFLOW := by
      simp only [f, getPc, s11, s7, getNext, getPutSame _ 0 _ (by decide)]
      rfl
    refine ⟨f, walk, ⟨⟨rfl, rfl, ?_, ?_⟩, rfl⟩,
      (result_overflow (m' := f.mem.read8) (status := (get f 0).toNat) (Nat.le_of_not_lt ok)).mpr ⟨hstatus, h.memory⟩, fun p _ => h.memory p⟩
    · intro i lo up
      exact saved i (by omega) (by omega)
    · exact saved 18 (by decide) (by decide)

private theorem canReadFootprint (e : Env) {m : Lantern.Reference.Memory} {a : Args}
    (he : Entry m a) (q : Lantern.Reference.Address) (hq : q ∈ dataBytes e false (footprint e m a)) :
    Within a.view viewBytes q := by
  have h := (List.mem_filter.mp hq).1
  have hh : q ∈ (DataAccess.mk false (addr a.view) 8).addresses ++
      ((DataAccess.mk false (addr (a.view + 8)) 8).addresses ++ []) := by
    by_cases hlt : seconds m a < 2 ^ 64 <;> simp only [footprint, hlt, ite_true, ite_false] at h <;> exact h
  rw [List.append_nil] at hh
  rcases List.mem_append.mp hh with hq | hq
  · obtain ⟨j,hj,rfl⟩ := List.mem_map.mp hq
    exact addr_within_sub he.viewFit (by decide : 0 + 8 ≤ 16) (List.mem_range.mp hj)
  · obtain ⟨j,hj,rfl⟩ := List.mem_map.mp hq
    exact addr_within_sub he.viewFit (by decide : 8 + 8 ≤ 16) (List.mem_range.mp hj)

private theorem canWriteFootprint (e : Env) {m : Lantern.Reference.Memory} {a : Args}
    (he : Entry m a) (q : Lantern.Reference.Address) (hq : q ∈ dataBytes e true (footprint e m a)) :
    Within a.out 8 q := by
  have h := (List.mem_filter.mp hq).1
  by_cases hlt : seconds m a < 2 ^ 64
  · rw [footprint, ite_eq_left hlt] at h
    change q ∈ (DataAccess.mk true (addr a.out) 8).addresses ++ [] at h
    rw [List.append_nil] at h
    obtain ⟨j,hj,rfl⟩ := List.mem_map.mp h
    exact addr_within_sub he.outFits (by decide : 0 + 8 ≤ 8) (List.mem_range.mp hj)
  · rw [footprint, ite_eq_right hlt] at h
    exact (List.not_mem_nil h).elim

private theorem noCalls (e : Env) (m : Lantern.Reference.Memory) (a : Args) :
    calls e (footprint e m a) = [] := by
  by_cases h : seconds m a < 2 ^ 64 <;> simp only [footprint, h, ite_true, ite_false] <;> rfl

attribute [local irreducible] result

private theorem guarantees (e : Env) (m : Lantern.Reference.Memory) (a : Args)
    (t : State) (evs : List Event)
    (postOk : result m a (get t 0).toNat t.mem.read8)
    (frame : ∀ p, ¬spec.writable m a p → t.mem.read8 p = m p)
    (hw : ∀ p ∈ dataBytes e true evs, Within a.out 8 p)
    (hr : ∀ p ∈ dataBytes e false evs, Within a.view viewBytes p)
    (hc : calls e evs = []) (hs : stackUse e evs ≤ 0) (hn : evs.length ≤ 12) :
    spec.Guarantees .arm64 stepBound (stack e) m a (project e t evs) := by
  refine ⟨postOk, fun p h => Or.inl (hw p h), fun p h => Or.inl (hr p h),
    fun p h _ _ => frame p h, fun _ _ h => h.elim, fun _ => rfl, ?_, hs, hn, rfl⟩
  intro c hh
  change c ∈ calls e evs at hh
  rw [hc] at hh
  exact (List.not_mem_nil hh).elim

attribute [local irreducible] seconds

theorem equal : spec.Equal .arm64 stepBound machine := by
  intro e m a he ha
  obtain ⟨t, walk, retOk, postOk, frame⟩ := execution e m a he ha
  refine ⟨⟨t, project e t (footprint e m a), footprint e m a, walk, rfl⟩, ?_⟩
  intro f run ex
  obtain ⟨trace, hw, rfl⟩ := ex
  obtain ⟨rfl, rfl⟩ := DWalk.unique hw walk
  refine ⟨guarantees e m a f (footprint e m a) postOk frame (canWriteFootprint e he)
    (canReadFootprint e he) (noCalls e m a) ?_ ?_, retOk⟩
  · change stackUse e (footprint e m a) ≤ 0
    apply Nat.le_of_eq
    apply stackUse_eq_zero_of_sp
    intro ev hev
    simp only [footprint, List.mem_append] at hev
    rcases hev with h | h <;> obtain ⟨i, _, rfl⟩ := List.mem_map.mp h <;> rfl
  · change (footprint e m a).length ≤ 12
    by_cases hlt : seconds m a < 2 ^ 64 <;> simp [footprint, hlt]

private theorem projectEq (e d : Env) (t u : State) (xs ys : List Event)
    (hd : ∀ w, dataBytes e w xs = dataBytes d w ys)
    (hc : calls e xs = calls d ys) (hn : xs.length = ys.length) :
    (project e t xs).reads = (project d u ys).reads ∧
    (project e t xs).writes = (project d u ys).writes ∧
    (project e t xs).calls = (project d u ys).calls ∧
    (project e t xs).effects = (project d u ys).effects ∧
    (project e t xs).steps = (project d u ys).steps :=
  ⟨hd false, hd true, hc, rfl, hn⟩

theorem publicTrace : spec.PublicTrace machine := by
  intro e₁ e₂ m₁ m₂ a f₁ f₂ run₁ run₂ he₁ he₂ ha₁ ha₂ hp hmem ex₁ ex₂
  obtain ⟨_, hw₁, _⟩ := execution e₁ m₁ a he₁ ha₁
  obtain ⟨_, hw₂, _⟩ := execution e₂ m₂ a he₂ ha₂
  obtain ⟨t₁, hx₁, rfl⟩ := ex₁
  obtain ⟨t₂, hx₂, rfl⟩ := ex₂
  rw [(DWalk.unique hx₁ hw₁).2, (DWalk.unique hx₂ hw₂).2]
  have hs₁ := publicSeconds he₁ hmem
  rcases hp with ⟨hb, hz, _, hk, _, hs, _⟩
  have hd (w : Bool) : dataBytes e₁ w (footprint e₁ m₁ a) = dataBytes e₂ w (footprint e₂ m₂ a) := by
    simp only [dataBytes, footprint, hs₁, List.map_cons, List.map_nil, atStep, pcAt, stack, image, hb, hz, hk, hs]
    by_cases hl : seconds m₂ a < 2 ^ 64 <;> simp only [hl, ite_true, ite_false, List.map_cons,
      List.map_nil, atStep, pcAt, hb, hs]
  refine projectEq e₁ e₂ f₁ f₂ (footprint e₁ m₁ a) (footprint e₂ m₂ a) hd ?_ ?_
  · exact (noCalls e₁ m₁ a).trans (noCalls e₂ m₂ a).symm
  · change (footprint e₁ m₁ a).length = (footprint e₂ m₂ a).length
    simp only [footprint, List.length_append, List.length_map, hs₁]

private def controlExecution (e : Env) (f : State) (pcs : List Lantern.Reference.Address) : Prop :=
  ∃ trace, DWalk e.prog e.mkEvent 0 e.state f trace ∧ pcs = trace.map Event.pc

abbrev ControlTrace : Prop :=
  ∀ (e₁ e₂ : Env) (m₁ m₂ : Lantern.Reference.Memory) (a : Args) (f₁ f₂ : State)
    (pcs₁ pcs₂ : List Lantern.Reference.Address), Entry m₁ a → Entry m₂ a →
    admitted e₁ m₁ a → admitted e₂ m₂ a → SamePublic e₁ e₂ →
    (∀ p, spec.readable m₁ a p → ¬spec.secret m₁ a p → m₁ p = m₂ p) →
    controlExecution e₁ f₁ pcs₁ → controlExecution e₂ f₂ pcs₂ → pcs₁ = pcs₂

theorem controlTrace : ControlTrace := by
  intro e₁ e₂ m₁ m₂ a f₁ f₂ pcs₁ pcs₂ he₁ he₂ ha₁ ha₂ hp hmem ex₁ ex₂
  obtain ⟨_, hw₁, _⟩ := execution e₁ m₁ a he₁ ha₁
  obtain ⟨_, hw₂, _⟩ := execution e₂ m₂ a he₂ ha₂
  obtain ⟨t₁, hx₁, rfl⟩ := ex₁
  obtain ⟨t₂, hx₂, rfl⟩ := ex₂
  rw [(DWalk.unique hx₁ hw₁).2, (DWalk.unique hx₂ hw₂).2]
  have heq := publicSeconds he₁ hmem
  simp only [footprint, heq, List.map_cons, List.map_nil, atStep, pcAt, hp.1, hp.2.2.2.2.2.1]
  by_cases hl : seconds m₂ a < 2 ^ 64 <;>
    simp only [hl, ite_true, ite_false, List.map_cons, List.map_nil, atStep, pcAt, hp.1, hp.2.2.2.2.2.1]

private def sampleArgs : Args := ⟨0x2000038, 0x2100000⟩
private def sampleBase : Lantern.Reference.Address := 0x37b040
private def sampleProg : Program := .ofWords sampleBase words0.toList
private def sampleData (q : Lantern.Reference.Address) : BitVec 8 :=
  if q = 0x2000038 then 88 else 0
private def sampleMem : Arm64.Memory := {
  cells := fun p => if sampleBase.toNat ≤ p.toNat ∧ p.toNat < sampleBase.toNat + 48 then
    some (some Perm.rx, sampleProg.code[(p - sampleBase).toNat]!)
    else some (some Perm.rw, sampleData p)
}
private def sampleEnv : Env := {
  state := {
    pc := sampleBase
    sp := 0x3000000
    regs := (RegFile.empty.write 0 (addr sampleArgs.view)).write 1 (addr sampleArgs.out)
    mem := sampleMem
    status := .Running
  }
  prog := sampleProg
  base := sampleBase
  textBytes := 48
  calleeName := fun _ => ""
  mkEvent := event
  stackBytes := 0
  entryOffset := 0
}

private theorem sampleLoaded : sampleProg.CodeLoaded sampleMem := by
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
  have hc : sampleMem.cells (sampleBase + addr i) = some (some Perm.rx, sampleProg.code[i]) := by
    simp only [sampleMem, hp, show sampleBase.toNat = 0x37b040 from rfl, hi']
    rw [ite_eq_left (by omega : 0x37b040 ≤ 0x37b040 + i ∧ 0x37b040 + i < 0x37b040 + 48),
      getElem!_pos sampleProg.code i hi]
  change sampleMem.read8 (sampleBase + addr i) = _ ∧ sampleMem.perm (sampleBase + addr i) = some Perm.rx ∧
    sampleMem.isLazyFree (sampleBase + addr i) = false
  simp [Arm64.Memory.read8, Arm64.Memory.perm, Arm64.Memory.isLazyFree, hc] <;> exact ⟨rfl, rfl⟩

private theorem samplePerm (q : Lantern.Reference.Address) (hq : 0x37b040 + 48 ≤ q.toNat) :
    sampleMem.canRead q 1 = true ∧ sampleMem.canWrite q 1 = true := by
  have hc : sampleMem.cells q = some (some Perm.rw, sampleData q) := by
    change (if 0x37b040 ≤ q.toNat ∧ q.toNat < 0x37b040 + 48 then _ else _) = _
    rw [ite_eq_right (by omega : ¬(0x37b040 ≤ q.toNat ∧ q.toNat < 0x37b040 + 48))]
  simp only [Arm64.Memory.canRead, Arm64.Memory.canWrite, Arm64.Memory.allPerm, Arm64.Memory.allNoLazyFree,
    Arm64.Memory.perm, Arm64.Memory.isLazyFree, hc]
  exact ⟨rfl, rfl⟩

theorem nonVacuity : ∃ e m a, spec.entry m a ∧ machine.admissible e m a := by
  refine ⟨sampleEnv, sampleMem.read8, sampleArgs, ?_, ?_⟩
  · change Entry sampleMem.read8 sampleArgs
    constructor
    all_goals first | (unfold Fits; decide) | (unfold Apart; decide) | (decide +kernel)
  · refine ⟨⟨rfl, rfl, rfl, rfl⟩,
      { loaded := sampleLoaded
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
      change 0x37b040 ≤ q.toNat ∧ q.toNat < 0x37b040 + 48 at h
      omega
    · intro q hq
      change 0x3000000 - 0 ≤ q.toNat ∧ q.toNat < 0x3000000 at hq
      omega
    · intro q hq
      change 0x2000038 ≤ q.toNat ∧ q.toNat < 0x2000038 + 16 at hq
      exact (samplePerm q (by omega)).1
    · intro q hq
      change 0x2100000 ≤ q.toNat ∧ q.toNat < 0x2100000 + 8 at hq
      exact samplePerm q (by omega)

end Lantern.ARM64.lantern_node_eth1_reach
