import LanternProofs.ARM64.lantern_seen_size.TailOps
import LanternProofs.ARM64.lantern_store_size.Execution
import LanternProofs.NodeEth1Reach.Arithmetic
import LanternReference.NodeEth1Period
import LanternModels.ARM64.lantern_node_eth1_periodImage
import LanternProofs.ARM64.lantern_app_store_slot.Loop

namespace Lantern.ARM64.NodeEth1Period

open Arm64 Lantern.Contract Lantern.Models Lantern.Models.ARM64
open Lantern.Reference Lantern.Reference.NodeEth1Period
open Lantern.Proofs.ARM64.Contract Lantern.Proofs.ARM64.Helpers Lantern.Proofs.ARM64.Helpers.Mem
open Lantern.Proofs.ARM64.lantern_app_store_slot
  (r get put load movZ regOp retInst event loadStep movZStep immOp subResult cmpStep subC subZ retStep
    getPutSame getPutOther getNext getPc pcAt advancePcAt)

set_option linter.unusedSimpArgs false
set_option maxRecDepth 16000
set_option maxHeartbeats 1200000

abbrev stepBound (_ : Lantern.Reference.Memory) (_ : Args) : Nat := 22


open Lantern.Proofs.ARM64.lantern_seen_size (lsr lsrStep lsl lslStep adds addsStep sumCarry)

def words (p : Preset) := match p with
  | .mainnet => lantern_node_eth1_period.words0
  | .minimal => lantern_node_eth1_period.words1

private def readField (dst base : Nat) (off : BitVec 64) : Instr :=
  .ldr .W64 .X64 false (r dst) (.Offset (r base) off)

private def publish : Instr := .str .X64 (r 9) (.Offset (r 3) 0)

open Lantern.Proofs.ARM64.lantern_store_size (zeroBranch)

private abbrev mulHigh : Instr := .dataProc3 .W64 .UMULH (r 12) (r 9) (r 10) .xzr
private abbrev mulLow : Instr := .dataProc3 .W64 .MADD (r 9) (r 9) (r 10) .xzr
private abbrev divHigh : Instr := .dataProc3 .W64 .UMULH (r 9) (r 9) (r 10) .xzr
private abbrev materialize : Instr := .condSelect .W64 .CSINC (r 11) .xzr .xzr .CC
private abbrev combine : Instr := .logicalShift .W64 .ORR (r 12) (r 12) (r 11) .LSL 0
private abbrev branch : Instr := .cbz .W64 true (r 12) 40
private abbrev insert (v : BitVec 16) (n : Nat) : Instr := .moveWide .W64 .MOVK (r 10) v n

def instrs (p : Preset) : Array Instr :=
  #[readField 9 0 0, readField 10 1 0, readField 11 2 0, lsr 9 9 (amount p),
    lsl 9 9 (amount p), mulHigh, mulLow, adds 9 9 11 0, materialize, combine,
    movZ 0 4, branch, movZ 10 0xf7cf, insert 0xe353 16, insert 0x9ba5 32,
    insert 0x20c4 48, lsr 9 9 3, divHigh, lsr 9 9 4, publish, movZ 0 0, retInst]

theorem decoded (p : Preset) (i : Fin 22) : decode (words p)[i.val]! = some (instrs p)[i.val]! := by
  cases p <;> decide +revert

def program (e : Env) (p : Preset) : Program := .ofWords e.base (words p).toList

structure Image (e : Env) (p : Preset) : Prop where
  offset : e.entryOffset = 0
  size : e.textBytes = 88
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
    (placed : e.prog.CodeLoaded s.mem) {i : Fin 22} (pc : s.pc = pcAt e i.val) :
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
  have hsize : e.prog.code.length = 88 := by
    rw [h.prog, program, ofWords_code_length]
    cases p <;> decide
  have hbase : e.prog.base = e.base := by rw [h.prog, program]; rfl
  have hout : ¬Within out 8 (e.prog.base + addr i) := fun hw => by
    apply apart _ hw
    rw [hbase, hsize] at hfit
    have hi' : i < 88 := hsize ▸ hi
    unfold image Within
    rw [h.size, hbase, BitVec.toNat_add, BitVec.toNat_ofNat,
      Nat.mod_eq_of_lt (by omega : i < 2 ^ 64), Nat.mod_eq_of_lt (by omega)]
    omega
  refine ⟨?_, ?_, ?_⟩
  · rwa [read8_write64_outside _ out hf v _ hout]
  · rwa [perm_write64]
  · exact isLazyFree_write64_false _ _ _ _ hl

local instance : Inhabited Event := ⟨⟨0, 0, [], none⟩⟩

theorem highStep (p : Program) (s : State) :
    p.evalInst mulHigh s = (put s 12
      ((((get s 9).zeroExtend 128 * (get s 10).zeroExtend 128) >>> 64).truncate 64)).advancePC := by
  simp [Program.evalInst, execInstWithSvc]
  rfl

theorem lowStep (p : Program) (s : State) :
    p.evalInst mulLow s = (put s 9 (get s 9 * get s 10)).advancePC := by
  simp [Program.evalInst, execInstWithSvc, State.readReg64]
  rfl

theorem divStep (p : Program) (s : State) :
    p.evalInst divHigh s = (put s 9
      ((((get s 9).zeroExtend 128 * (get s 10).zeroExtend 128) >>> 64).truncate 64)).advancePC := by
  simp [Program.evalInst, execInstWithSvc]
  rfl

private theorem combineStep (p : Program) (s : State) :
    p.evalInst combine s = (put s 12 (get s 12 ||| get s 11)).advancePC := by
  simp [Program.evalInst, execInstWithSvc, shiftVal, shift64, evalLogical, State.readReg, State.writeReg]

private theorem hiEq (x y : BitVec 64) :
    (((x.zeroExtend 128 * y.zeroExtend 128) >>> 64).truncate 64) = high x y := by
  have hh := Lantern.Proofs.NodeEth1Reach.highProduct x.isLt y.isLt
  simp only [addr, BitVec.ofNat_toNat] at hh
  exact hh

private theorem carryEq (m : Lantern.Reference.Memory) (a : Args) :
    (if ConditionHolds .CC (AddWithCarry64 (low m a) (addr (u64At m a.genesis)) false).2
     then (0 : BitVec 64) else 1) = carry m a := by
  have hl := (low m a).isLt
  have hg := SeenSize.u64At_lt m a.genesis
  by_cases hc : 2^64 ≤ (low m a).toNat + u64At m a.genesis
  · simp only [ConditionHolds, sumCarry, word, hc, decide_true, Bool.not_true, Bool.false_eq_true,
      ite_false, carry, sum, BitVec.toNat_add]
    rw [Nat.mod_eq_sub_mod hc, Nat.mod_eq_of_lt (by omega), ite_eq_left (by omega)]
  · simp only [ConditionHolds, sumCarry, word, hc, decide_false, Bool.not_false, ite_true,
      carry, sum, BitVec.toNat_add]
    rw [Nat.mod_eq_of_lt (by omega), ite_eq_right (by omega)]

def atStep (e : Env) (a : Args) (i : Nat) : Event :=
  ⟨pcAt e i, e.state.sp, match i with
    | 0 => [⟨false, addr a.slot, 8⟩]
    | 1 => [⟨false, addr a.duration, 8⟩]
    | 2 => [⟨false, addr a.genesis, 8⟩]
    | 19 => [⟨true, addr a.out, 8⟩]
    | _ => [], none⟩

def footprint (e : Env) (m : Lantern.Reference.Memory) (a : Args) :=
  [0,1,2,3,4,5,6,7,8,9,10,11].map (atStep e a) ++
    (if total m a < 2 ^ 64 then [12,13,14,15,16,17,18,19,20,21] else [21]).map (atStep e a)

private theorem uintRead (e : Env) {m : Lantern.Reference.Memory} {a : Args}
    (ha : admitted e m a) (p : Nat) : e.state.mem.read64 (addr p) = addr (u64At m p) := by
  apply BitVec.eq_of_toNat_eq
  rw [read64_toNat_eq_u64At _ _ ha.2.memory, BitVec.toNat_ofNat,
    Nat.mod_eq_of_lt (SeenSize.u64At_lt m p)]


private abbrev Fragment (e : Env) (s t : State) (ev : Event) : Prop :=
  ∀ f events, DWalk e.prog e.mkEvent 0 t f events → DWalk e.prog e.mkEvent 0 s f (ev :: events)

private theorem one {e : Env} {s t : State} {ev : Event} {i : Fin 22}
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

private theorem wroteWord {e : Env} {m : Lantern.Reference.Memory} {a : Args}
    (he : Entry m a) (ha : admitted e m a) (f : State) (val : BitVec 64)
    (ok : total m a < 2^64) (status : (get f 0).toNat = Status.OK)
    (mem : f.mem = e.state.mem.write64 (addr a.out) val) (hv : val.toNat = total m a / 1000) :
    result m a (get f 0).toNat f.mem.read8 ∧ (∀ p, ¬spec.writable m a p → f.mem.read8 p = m p) := by
  rw [mem, result_ok ok]
  refine ⟨⟨status, ?_⟩, ?_⟩
  · rw [← hv]
    exact ⟨val.isLt, readLE_write64 e.state.mem a.out val he.outFits⟩
  · intro p hp
    rw [read8_write64_outside _ _ he.outFits _ _ hp, ha.2.memory]

private theorem successRun (e : Env) (m : Lantern.Reference.Memory) (a : Args)
    (he : Entry m a) (ha : admitted e m a) (s16 : State) (time scale : BitVec 64)
    (hv : (high (time >>> (3 : Nat)) scale >>> (4 : Nat)).toNat = total m a / 1000)
    (at16 : s16.pc = pcAt e 16) (factor : get s16 10 = scale)
    (outArg : get s16 3 = addr a.out) (sumArg : get s16 9 = time)
    (ok : total m a < 2^64) (memory : s16.mem = e.state.mem)
    (running : s16.status = .Running) (sp : s16.sp = e.state.sp)
    (fp : floatingState s16 = floatingState e.state)
    (saved11 : ∀ i, 18 ≤ i → i ≤ 30 → get s16 i = get e.state i)
    (pre : ∀ f events, DWalk e.prog e.mkEvent 0 s16 f events →
      DWalk e.prog e.mkEvent 0 e.state f ([0,1,2,3,4,5,6,7,8,9,10,11,12,13,14,15].map (atStep e a) ++ events)) :
    ∃ f, DWalk e.prog e.mkEvent 0 e.state f (footprint e m a) ∧ (machine).returned e f ∧
      result m a (get f 0).toNat f.mem.read8 ∧
      (∀ p, ¬spec.writable m a p → f.mem.read8 p = m p) := by
  have hi := ha.1
  have h := ha.2
  have loaded : e.prog.CodeLoaded s16.mem := memory.symm ▸ h.loaded
  let halfTime := time >>> (3 : Nat)
  let s17 := (put s16 9 halfTime).advancePC
  let s18 := (put s17 9 (high halfTime scale)).advancePC
  let val := high halfTime scale >>> (4 : Nat)
  let s19 := (put s18 9 val).advancePC
  let post := e.state.mem.write64 (addr a.out) val
  let s20 := (s19.setMem post).advancePC
  let s21 := (put s20 0 0).advancePC
  have at17 : s17.pc = pcAt e 17 := advancePcAt at16
  have at18 : s18.pc = pcAt e 18 := advancePcAt at17
  have at19 : s19.pc = pcAt e 19 := advancePcAt at18
  have at20 : s20.pc = pcAt e 20 := advancePcAt at19
  have at21 : s21.pc = pcAt e 21 := advancePcAt at20
  have got16 : e.prog.evalInst (instrs a.preset)[16]! s16 = s17 := by
    change e.prog.evalInst (lsr 9 9 3) s16 = _
    rw [lsrStep _ _ _ _ _ (by decide)]
    change (put s16 9 (get s16 9 >>> (3 : Nat))).advancePC = _
    simp (config := {decide := true}) only [s17,sumArg,
      getNext,getPutOther,getPutSame,getPS,getPc]
    rfl
  have got17 : e.prog.evalInst (instrs a.preset)[17]! s17 = s18 := by
    change e.prog.evalInst divHigh s17 = _
    rw [divStep,hiEq]
    simp (config := {decide := true}) only [s18,s17,factor,getNext,getPutOther,getPutSame]
  have got18 : e.prog.evalInst (instrs a.preset)[18]! s18 = s19 := by
    change e.prog.evalInst (lsr 9 9 4) s18 = _
    rw [lsrStep _ _ _ _ _ (by decide)]
    change (put s18 9 (get s18 9 >>> (4 : Nat))).advancePC = _
    simp (config := {decide := true}) only [s18,getNext,getPutSame]
    rfl
  have out19 : get s19 3 = addr a.out := by
    simp (config := {decide := true}) only [s19,s18,s17,
      getNext, getPc, getPS, getPutOther, outArg]
  have got19 : e.prog.evalInst (instrs a.preset)[19]! s19 = s20 := by
    have perm : s19.mem.canWrite (get s19 3) 8 = true := by
      rw [out19,show s19.mem = e.state.mem from memory]
      exact canWrite8_of_canWrite1 _ _ (fun _ hj =>
        (h.writePerm _ (addr_within_sub he.outFits (by decide : 0 + 8 ≤ 8) hj)).2)
    change e.prog.evalInst publish s19 = _
    rw [storeStep _ _ perm, out19,show s19.mem = e.state.mem from memory]
    simp (config := {decide := true}) only [s19,getNext,getPutSame,memory]
    rfl
  have got20 : e.prog.evalInst (instrs a.preset)[20]! s20 = s21 := movZStep e.prog s20 0 0
  have hmem : e.prog.CodeLoaded post := codeAfterStore hi he.outFits val h.dataApart h.loaded
  have saved (i : Nat) (lo : 18 ≤ i) (up : i ≤ 30) : get s21 i = get e.state i := by
    have hn (j : Nat) (hj : j ≤ 10) : BitVec.ofNat 5 i ≠ BitVec.ofNat 5 j := by
      intro heq
      have hx := congrArg BitVec.toNat heq
      rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega : i < 2 ^ 5),
        BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega : j < 2 ^ 5)] at hx
      omega
    have getMem (s : State) (mem : Arm64.Memory) (j : Nat) : get (s.setMem mem) j = get s j := rfl
    simp only [s21,s20,s19,s18,s17, getNext, getMem, getPc, getPutOther _ _ _ _ (hn 0 (by decide)),
      getPutOther _ _ _ _ (hn 9 (by decide)), getPutOther _ _ _ _ (hn 10 (by decide)), saved11 i lo up]
  have obs19 : event (instrs a.preset)[19]! s19 = atStep e a 19 := by
    have out19' : get s19 3 + 0 = addr a.out := (BitVec.add_zero _).trans out19
    exact Event.mk.injEq .. |>.mpr ⟨at19, sp, congrArg (fun p => [DataAccess.mk true p 8]) out19', rfl⟩
  have obs16 : event (instrs a.preset)[16]! s16 = atStep e a 16 := by
    exact Event.mk.injEq .. |>.mpr ⟨at16, sp, rfl, rfl⟩
  have obs17 : event (instrs a.preset)[17]! s17 = atStep e a 17 := by
    exact Event.mk.injEq .. |>.mpr ⟨at17, sp, rfl, rfl⟩
  have obs18 : event (instrs a.preset)[18]! s18 = atStep e a 18 := by
    exact Event.mk.injEq .. |>.mpr ⟨at18, sp, rfl, rfl⟩
  have obs20 : event (instrs a.preset)[20]! s20 = atStep e a 20 := by
    exact Event.mk.injEq .. |>.mpr ⟨at20, sp, rfl, rfl⟩
  let f := s21.setPC (ret e)
  have got21 : e.prog.evalInst (instrs a.preset)[21]! s21 = f := by
    change e.prog.evalInst retInst s21 = _
    rw [retStep, saved 30 (by decide) (by decide)]
    rfl
  have obs21 : event (instrs a.preset)[21]! s21 = atStep e a 21 := by
    exact Event.mk.injEq .. |>.mpr ⟨at21, sp, rfl, rfl⟩
  have w21 : DWalk e.prog e.mkEvent 0 s21 f [atStep e a 21] := by
    have one := DWalk.last (s := s21) (prog := e.prog) (mkEv := e.mkEvent) running
      (fetch (s := s21) (i := ⟨21, by decide⟩) hi hmem at21) (by rfl) (by rw [got21]; exact running)
    rw [got21, show e.mkEvent (instrs a.preset)[21]! s21 = _ from (congrFun (congrFun hi.mkEvent (instrs a.preset)[21]!) s21).trans obs21] at one
    exact one
  have walk : DWalk e.prog e.mkEvent 0 e.state f (footprint e m a) := by
    rw [footprint, ite_eq_left ok]
    exact pre _ _ (one (s := s16) (t := s17) (i := ⟨16, by decide⟩) hi loaded running at16 rfl rfl got16 obs16 _ _
      (one (s := s17) (t := s18) (i := ⟨17, by decide⟩) hi loaded running at17 rfl rfl got17 obs17 _ _
      (one (s := s18) (t := s19) (i := ⟨18, by decide⟩) hi loaded running at18 rfl rfl got18 obs18 _ _
      (one (s := s19) (t := s20) (i := ⟨19, by decide⟩) hi loaded running at19 rfl rfl got19 obs19 _ _
      (one (s := s20) (t := s21) (i := ⟨20, by decide⟩) hi hmem running at20 rfl rfl got20 obs20 _ _ w21)))))
  have hstatus : (get f 0).toNat = Status.OK := by
    simp only [f, getPc, s21, getNext, getPutSame _ 0 _ (by decide)]
    rfl
  refine ⟨f, walk, ⟨⟨rfl, sp, ?_, ?_⟩, fp⟩, wroteWord he ha f val ok hstatus rfl hv⟩
  · intro i lo up
    change get f i = get e.state i
    rw [show f = s21.setPC (ret e) from rfl, getPc]
    exact saved i (Nat.le_trans (by decide : 18 ≤ 19) lo) (Nat.le_trans up (by decide : 29 ≤ 30))
  · change get f 18 = get e.state 18
    rw [show f = s21.setPC (ret e) from rfl, getPc]
    exact saved 18 (by decide) (by decide)

private theorem completeRun (e : Env) (m : Lantern.Reference.Memory) (a : Args)
    (he : Entry m a) (ha : admitted e m a) (s11 : State)
    (at11 : s11.pc = pcAt e 11) (flag11 : get s11 12 = flag m a)
    (outArg : get s11 3 = addr a.out) (sumArg : get s11 9 = sum m a)
    (status : get s11 0 = 4) (memory : s11.mem = e.state.mem)
    (running : s11.status = .Running) (sp : s11.sp = e.state.sp)
    (fp : floatingState s11 = floatingState e.state)
    (saved11 : ∀ i, 18 ≤ i → i ≤ 30 → get s11 i = get e.state i)
    (pre : ∀ f events, DWalk e.prog e.mkEvent 0 s11 f events →
      DWalk e.prog e.mkEvent 0 e.state f ([0,1,2,3,4,5,6,7,8,9,10].map (atStep e a) ++ events)) :
    ∃ f, DWalk e.prog e.mkEvent 0 e.state f (footprint e m a) ∧ (machine).returned e f ∧
      result m a (get f 0).toNat f.mem.read8 ∧
      (∀ p, ¬spec.writable m a p → f.mem.read8 p = m p) := by
  have hi := ha.1
  have h := ha.2
  have loaded : e.prog.CodeLoaded s11.mem := memory.symm ▸ h.loaded
  have obs11 : event (instrs a.preset)[11]! s11 = atStep e a 11 := by
    exact Event.mk.injEq .. |>.mpr ⟨at11, sp, rfl, rfl⟩
  have safe := flag_ok m a
  by_cases ok : total m a < 2 ^ 64
  · let s12 := s11.setPC (pcAt e 12)
    let s13 := (put s12 10 0xf7cf).advancePC
    let s14 := (put s13 10 0xe353f7cf).advancePC
    let s15 := (put s14 10 0x9ba5e353f7cf).advancePC
    let s16 := (put s15 10 magic).advancePC
    have at12 : s12.pc = pcAt e 12 := rfl
    have at13 : s13.pc = pcAt e 13 := advancePcAt at12
    have at14 : s14.pc = pcAt e 14 := advancePcAt at13
    have at15 : s15.pc = pcAt e 15 := advancePcAt at14
    have at16 : s16.pc = pcAt e 16 := advancePcAt at15
    have got11 : e.prog.evalInst (instrs a.preset)[11]! s11 = s12 := by
      have hc : ((get s11 12 != 0#64) == true) = false := by rw [flag11, safe.mpr ok]; rfl
      change e.prog.evalInst branch s11 = _
      rw [zeroBranch e.prog s11 true 12 40 false hc, at11]
      simp only [Bool.false_eq_true, ite_false, s12]
      unfold pcAt
      rw [BitVec.add_assoc]
      rfl
    have got12 : e.prog.evalInst (instrs a.preset)[12]! s12 = s13 := movZStep _ _ 10 0xf7cf
    have got13 : e.prog.evalInst (instrs a.preset)[13]! s13 = s14 := by
      change (put s13 10 ((get s13 10 &&& ~~~(0xffff#64 <<< (16 : Nat))) |||
        ((0xe353#16).zeroExtend 64 <<< (16 : Nat)))).advancePC = _
      simp (config := {decide := true}) only [s13,getNext,getPutSame]
      rfl
    have got14 : e.prog.evalInst (instrs a.preset)[14]! s14 = s15 := by
      change (put s14 10 ((get s14 10 &&& ~~~(0xffff#64 <<< (32 : Nat))) |||
        ((0x9ba5#16).zeroExtend 64 <<< (32 : Nat)))).advancePC = _
      simp (config := {decide := true}) only [s14,getNext,getPutSame]
      rfl
    have got15 : e.prog.evalInst (instrs a.preset)[15]! s15 = s16 := by
      change (put s15 10 ((get s15 10 &&& ~~~(0xffff#64 <<< (48 : Nat))) |||
        ((0x20c4#16).zeroExtend 64 <<< (48 : Nat)))).advancePC = _
      simp (config := {decide := true}) only [s15,getNext,getPutSame]
      rfl
    have obs12 : event (instrs a.preset)[12]! s12 = atStep e a 12 := by
      exact Event.mk.injEq .. |>.mpr ⟨at12, sp, rfl, rfl⟩
    have obs13 : event (instrs a.preset)[13]! s13 = atStep e a 13 := by
      exact Event.mk.injEq .. |>.mpr ⟨at13, sp, rfl, rfl⟩
    have obs14 : event (instrs a.preset)[14]! s14 = atStep e a 14 := by
      exact Event.mk.injEq .. |>.mpr ⟨at14, sp, rfl, rfl⟩
    have obs15 : event (instrs a.preset)[15]! s15 = atStep e a 15 := by
      exact Event.mk.injEq .. |>.mpr ⟨at15, sp, rfl, rfl⟩
    have saved (i : Nat) (lo : 18 ≤ i) (up : i ≤ 30) : get s16 i = get e.state i := by
      have hn : BitVec.ofNat 5 i ≠ BitVec.ofNat 5 10 := by
        intro eq
        have hx := congrArg BitVec.toNat eq
        rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega : i < 2 ^ 5)] at hx
        change i = 10 at hx
        omega
      simp only [s16,s15,s14,s13,s12,getNext,getPc,getPutOther _ _ _ _ hn,saved11 i lo up]
    refine successRun e m a he ha s16 (sum m a) magic (pick_nat m a ok) at16 ?_ ?_ ?_ ok memory running sp fp saved ?_
    · simp (config := {decide := true}) only [s16,getNext,getPutSame]
    · simp (config := {decide := true}) only [s16,s15,s14,s13,s12,getNext,getPc,getPutOther,outArg]
    · simp (config := {decide := true}) only [s16,s15,s14,s13,s12,getNext,getPc,getPutOther,sumArg]
    · intro f events rest
      exact pre _ _ (one (s := s11) (t := s12) (i := ⟨11, by decide⟩) hi loaded running at11 rfl rfl got11 obs11 _ _
          (one (s := s12) (t := s13) (i := ⟨12, by decide⟩) hi loaded running at12 rfl rfl got12 obs12 _ _
          (one (s := s13) (t := s14) (i := ⟨13, by decide⟩) hi loaded running at13 rfl rfl got13 obs13 _ _
          (one (s := s14) (t := s15) (i := ⟨14, by decide⟩) hi loaded running at14 rfl rfl got14 obs14 _ _
          (one (s := s15) (t := s16) (i := ⟨15, by decide⟩) hi loaded running at15 rfl rfl got15 obs15 _ _ rest)))))
  · let s21 := s11.setPC (pcAt e 21)
    have at21 : s21.pc = pcAt e 21 := rfl
    have got11 : e.prog.evalInst (instrs a.preset)[11]! s11 = s21 := by
      have hc : ((get s11 12 != 0#64) == true) = true := by
        rw [flag11]
        simp
        exact mt safe.mp ok
      change e.prog.evalInst branch s11 = _
      rw [zeroBranch e.prog s11 true 12 40 true hc, at11]
      simp only [ite_true, s21]
      unfold pcAt
      rw [BitVec.add_assoc]
      rfl
    have hmem : e.prog.CodeLoaded s21.mem := loaded
    have saved (i : Nat) (lo : 18 ≤ i) (up : i ≤ 30) : get s21 i = get e.state i := by
      rw [show s21 = s11.setPC (pcAt e 21) from rfl, getPc]
      exact saved11 i lo up
    let f := s21.setPC (ret e)
    have got21 : e.prog.evalInst (instrs a.preset)[21]! s21 = f := by
      change e.prog.evalInst retInst s21 = _
      rw [retStep, saved 30 (by decide) (by decide)]
      rfl
    have obs21 : event (instrs a.preset)[21]! s21 = atStep e a 21 := by
      exact Event.mk.injEq .. |>.mpr ⟨at21, sp, rfl, rfl⟩
    have w21 : DWalk e.prog e.mkEvent 0 s21 f [atStep e a 21] := by
      have one := DWalk.last (s := s21) (prog := e.prog) (mkEv := e.mkEvent) running
        (fetch (s := s21) (i := ⟨21, by decide⟩) hi hmem at21) (by rfl) (by rw [got21]; exact running)
      rw [got21, show e.mkEvent (instrs a.preset)[21]! s21 = _ from (congrFun (congrFun hi.mkEvent (instrs a.preset)[21]!) s21).trans obs21] at one
      exact one
    have walk : DWalk e.prog e.mkEvent 0 e.state f (footprint e m a) := by
      rw [footprint, ite_eq_right ok]
      exact pre _ _ (one (s := s11) (t := s21) (i := ⟨11, by decide⟩) hi loaded running at11 rfl rfl got11 obs11 _ _ w21)
    have hstatus : (get f 0).toNat = Status.INVALID_OVERFLOW := by
      simp only [f, getPc, s21, status]
      rfl
    refine ⟨f, walk, ⟨⟨rfl, sp, ?_, ?_⟩, fp⟩,
      (result_overflow (m' := f.mem.read8) (status := (get f 0).toNat) (Nat.le_of_not_lt ok)).mpr ⟨hstatus, fun p => by change s11.mem.read8 p = _;rw [memory,h.memory]⟩, fun p _ => by change s11.mem.read8 p = _;rw [memory,h.memory]⟩
    · intro i lo up
      change get f i = get e.state i
      rw [show f = s21.setPC (ret e) from rfl, getPc]
      exact saved i (Nat.le_trans (by decide : 18 ≤ 19) lo) (Nat.le_trans up (by decide : 29 ≤ 30))
    · change get f 18 = get e.state 18
      rw [show f = s21.setPC (ret e) from rfl, getPc]
      exact saved 18 (by decide) (by decide)

theorem execution (e : Env) (m : Lantern.Reference.Memory) (a : Args)
    (he : Entry m a) (ha : admitted e m a) :
    ∃ f, DWalk e.prog e.mkEvent 0 e.state f (footprint e m a) ∧ (machine).returned e f ∧
      result m a (get f 0).toNat f.mem.read8 ∧
      (∀ p, ¬spec.writable m a p → f.mem.read8 p = m p) := by
  have hi := ha.1
  have h := ha.2
  let s0 := e.state
  have slotArg : get s0 0 = addr a.slot := h.argRegs 0 (by simp [argsList])
  have durationArg : get s0 1 = addr a.duration := h.argRegs 1 (by simp [argsList])
  have genesisArg : get s0 2 = addr a.genesis := h.argRegs 2 (by simp [argsList])
  have outArg : get s0 3 = addr a.out := h.argRegs 3 (by simp [argsList])

  let key := addr (u64At m a.slot)
  let len := addr (u64At m a.duration)
  let fork := addr (u64At m a.genesis)
  let epochVal := shifted m a
  let s1 := (put s0 9 key).advancePC
  let s2 := (put s1 10 len).advancePC
  let s3 := (put s2 11 fork).advancePC
  let s4 := (put s3 9 epochVal).advancePC
  let s5 := (put s4 9 (aligned m a)).advancePC
  let s6 := (put s5 12 (upper m a)).advancePC
  let s7 := (put s6 9 (low m a)).advancePC
  let s8 := ((put s7 9 (sum m a)).setPState (AddWithCarry64 (low m a) fork false).2).advancePC
  let s9 := (put s8 11 (carry m a)).advancePC
  let s10 := (put s9 12 (flag m a)).advancePC
  let s11 := (put s10 0 4).advancePC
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
  have in1 : get s1 1 + 0 = addr (a.duration + 0) := by
    simp (config := {decide := true}) only [s1, getPS, getNext, getPutOther, durationArg, addr, BitVec.ofNat_add]
    <;> rfl
  have got1 : e.prog.evalInst (instrs a.preset)[1]! s1 = s2 := by
    have perm : s1.mem.canRead (get s1 1 + 0) 8 = true := by
      rw [in1]
      exact canRead8_of_canRead1 _ _ (fun _ hj => h.readPerm _ (Or.inr (Or.inl (addr_within_sub he.durationFits (by decide : 0 + 8 ≤ 8) hj))))
    rw [show (instrs a.preset)[1]! = readField 10 1 0 from rfl, loadField _ _ _ _ _ perm, in1,
      show s1.mem = e.state.mem from rfl, uintRead e ha]
    <;> rfl
  have in2 : get s2 2 + 0 = addr (a.genesis + 0) := by
    simp (config := {decide := true}) only [s2, s1, getPS, getNext, getPutOther, genesisArg, addr, BitVec.ofNat_add]
    <;> rfl
  have got2 : e.prog.evalInst (instrs a.preset)[2]! s2 = s3 := by
    have perm : s2.mem.canRead (get s2 2 + 0) 8 = true := by
      rw [in2]
      exact canRead8_of_canRead1 _ _ (fun _ hj => h.readPerm _ (Or.inr (Or.inr (addr_within_sub he.genesisFits (by decide : 0 + 8 ≤ 8) hj))))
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
    change e.prog.evalInst (lsl 9 9 (amount a.preset)) s4 = _
    rw [lslStep _ _ _ _ _ (by cases a.preset <;> decide) (by cases a.preset <;> decide)]
    change (put s4 9 (get s4 9 <<< amount a.preset)).advancePC = _
    rw [show get s4 9 = epochVal from getPutSame s3 9 epochVal (by decide)]
    rfl
  have got5 : e.prog.evalInst (instrs a.preset)[5]! s5 = s6 := by
    change e.prog.evalInst mulHigh s5 = _
    rw [highStep,hiEq]
    simp (config := {decide := true}) only [s6,s5,s4,s3,s2,getNext,getPutSame,getPutOther]
    rfl
  have got6 : e.prog.evalInst (instrs a.preset)[6]! s6 = s7 := by
    change e.prog.evalInst mulLow s6 = _
    rw [lowStep]
    simp (config := {decide := true}) only [s7,s6,s5,s4,s3,s2,getNext,getPutSame,getPutOther]
    rfl
  have got7 : e.prog.evalInst (instrs a.preset)[7]! s7 = s8 := by
    change e.prog.evalInst (adds 9 9 11 0) s7 = _
    rw [addsStep _ _ _ _ _ _ (by decide)]
    change ((put s7 9 (get s7 9 + (get s7 11 <<< (0 : Nat)))).setPState
      (AddWithCarry64 (get s7 9) (get s7 11 <<< (0 : Nat)) false).2).advancePC = _
    simp (config := {decide := true}) only [s8,s7,s6,s5,s4,s3,getNext,getPutSame,getPutOther,
      BitVec.shiftLeft_zero]
    rfl
  have got8 : e.prog.evalInst (instrs a.preset)[8]! s8 = s9 := by
    change (put s8 11 (if ConditionHolds .CC (AddWithCarry64 (low m a) fork false).2
      then 0 else 1)).advancePC = _
    rw [carryEq]
  have got9 : e.prog.evalInst (instrs a.preset)[9]! s9 = s10 := by
    change e.prog.evalInst combine s9 = _
    rw [combineStep]
    simp (config := {decide := true}) only [s10,s9,s8,s7,s6,getPS,getNext,getPutSame,getPutOther]
    rfl
  have got10 : e.prog.evalInst (instrs a.preset)[10]! s10 = s11 := movZStep _ _ 0 4
  have flag11 : get s11 12 = flag m a := by
    simp (config := {decide := true}) only [s11,s10,getNext,getPutSame,getPutOther]
  have saved11 (i : Nat) (lo : 18 ≤ i) (up : i ≤ 30) : get s11 i = get e.state i := by
    have hn (j : Nat) (hj : j ≤ 12) : BitVec.ofNat 5 i ≠ BitVec.ofNat 5 j := by
      intro heq
      have hx := congrArg BitVec.toNat heq
      rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega : i < 2 ^ 5),
        BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega : j < 2 ^ 5)] at hx
      omega
    simp (config := {decide := true}) only [s11,s10,s9,s8,getPS,s7, s6, s5, s4, s3, s2, s1, s0,
      getNext, getPutOther _ _ _ _ (hn _ (by decide : 0 ≤ 12)),
      getPutOther _ _ _ _ (hn _ (by decide : 9 ≤ 12)), getPutOther _ _ _ _ (hn _ (by decide : 10 ≤ 12)),
      getPutOther _ _ _ _ (hn _ (by decide : 11 ≤ 12)), getPutOther _ _ _ _ (hn 12 (by decide))]
  have obs0 : event (instrs a.preset)[0]! s0 = atStep e a 0 := by
    exact Event.mk.injEq .. |>.mpr ⟨at0, rfl, congrArg (fun p => [DataAccess.mk false p 8]) in0, rfl⟩
  have obs1 : event (instrs a.preset)[1]! s1 = atStep e a 1 := by
    exact Event.mk.injEq .. |>.mpr ⟨at1, rfl, congrArg (fun p => [DataAccess.mk false p 8]) in1, rfl⟩
  have obs2 : event (instrs a.preset)[2]! s2 = atStep e a 2 := by
    exact Event.mk.injEq .. |>.mpr ⟨at2, rfl, congrArg (fun p => [DataAccess.mk false p 8]) in2, rfl⟩
  have obs3 : event (instrs a.preset)[3]! s3 = atStep e a 3 := by
    exact congrArg (fun p => Event.mk p e.state.sp [] none) at3
  have obs4 : event (instrs a.preset)[4]! s4 = atStep e a 4 := by
    exact congrArg (fun p => Event.mk p e.state.sp [] none) at4
  have obs5 : event (instrs a.preset)[5]! s5 = atStep e a 5 := by
    exact congrArg (fun p => Event.mk p e.state.sp [] none) at5
  have obs6 : event (instrs a.preset)[6]! s6 = atStep e a 6 := by
    exact congrArg (fun p => Event.mk p e.state.sp [] none) at6
  have obs7 : event (instrs a.preset)[7]! s7 = atStep e a 7 := by
    exact congrArg (fun p => Event.mk p e.state.sp [] none) at7
  have obs8 : event (instrs a.preset)[8]! s8 = atStep e a 8 := by
    exact congrArg (fun p => Event.mk p e.state.sp [] none) at8
  have obs9 : event (instrs a.preset)[9]! s9 = atStep e a 9 := by
    exact congrArg (fun p => Event.mk p e.state.sp [] none) at9
  have obs10 : event (instrs a.preset)[10]! s10 = atStep e a 10 := by
    exact congrArg (fun p => Event.mk p e.state.sp [] none) at10
  have pre (f : State) (events : List Event) (w : DWalk e.prog e.mkEvent 0 s11 f events) :
      DWalk e.prog e.mkEvent 0 s0 f ([0,1,2,3,4,5,6,7,8,9,10].map (atStep e a) ++ events) := by
    exact (one (s := s0) (t := s1) (i := ⟨0, by decide⟩) hi h.loaded h.running at0 rfl rfl got0 obs0 _ _
      (one (s := s1) (t := s2) (i := ⟨1, by decide⟩) hi h.loaded h.running at1 rfl rfl got1 obs1 _ _
      (one (s := s2) (t := s3) (i := ⟨2, by decide⟩) hi h.loaded h.running at2 rfl rfl got2 obs2 _ _
      (one (s := s3) (t := s4) (i := ⟨3, by decide⟩) hi h.loaded h.running at3 rfl rfl got3 obs3 _ _
      (one (s := s4) (t := s5) (i := ⟨4, by decide⟩) hi h.loaded h.running at4 rfl rfl got4 obs4 _ _
      (one (s := s5) (t := s6) (i := ⟨5, by decide⟩) hi h.loaded h.running at5 rfl rfl got5 obs5 _ _
      (one (s := s6) (t := s7) (i := ⟨6, by decide⟩) hi h.loaded h.running at6 rfl rfl got6 obs6 _ _
      (one (s := s7) (t := s8) (i := ⟨7, by decide⟩) hi h.loaded h.running at7 rfl rfl got7 obs7 _ _
      (one (s := s8) (t := s9) (i := ⟨8, by decide⟩) hi h.loaded h.running at8 rfl rfl got8 obs8 _ _
      (one (s := s9) (t := s10) (i := ⟨9, by decide⟩) hi h.loaded h.running at9 rfl rfl got9 obs9 _ _
      (one (s := s10) (t := s11) (i := ⟨10, by decide⟩) hi h.loaded h.running at10 rfl rfl got10 obs10 _ _ w)))))))))))
  refine completeRun e m a he ha s11 at11 flag11 ?_ ?_ ?_ rfl h.running rfl rfl saved11 pre
  · simp (config := {decide := true}) only [s11,s10,s9,s8,s7,s6,s5,s4,s3,s2,s1,getPS,getNext,getPutOther,outArg]
  · simp (config := {decide := true}) only [s11,s10,s9,s8,getPS,getNext,getPutOther,getPutSame]
  · simp (config := {decide := true}) only [s11,getNext,getPutSame]

private theorem canReadFootprint (e : Env) {m : Lantern.Reference.Memory} {a : Args}
    (he : Entry m a) (q : Lantern.Reference.Address) (hq : q ∈ dataBytes e false (footprint e m a)) :
    Readable a q := by
  have h := (List.mem_filter.mp hq).1
  have hh : q ∈ (DataAccess.mk false (addr (a.slot + 0)) 8).addresses ++
    (DataAccess.mk false (addr (a.duration + 0)) 8).addresses ++
    (DataAccess.mk false (addr (a.genesis + 0)) 8).addresses ++ [] := by
    by_cases hlt : total m a < 2 ^ 64 <;> simp only [footprint,hlt,ite_true,ite_false] at h <;> exact h
  simp only [List.mem_append, List.not_mem_nil, or_false] at hh
  rcases hh with (h|h)|h
  · obtain ⟨j,hj,rfl⟩ := List.mem_map.mp h
    exact Or.inl (addr_within_sub he.slotFits (by decide : 0 + 8 ≤ 8) (List.mem_range.mp hj))
  · obtain ⟨j,hj,rfl⟩ := List.mem_map.mp h
    exact Or.inr (Or.inl (addr_within_sub he.durationFits (by decide : 0 + 8 ≤ 8) (List.mem_range.mp hj)))
  · obtain ⟨j,hj,rfl⟩ := List.mem_map.mp h
    exact Or.inr (Or.inr (addr_within_sub he.genesisFits (by decide : 0 + 8 ≤ 8) (List.mem_range.mp hj)))

private theorem canWriteFootprint (e : Env) {m : Lantern.Reference.Memory} {a : Args}
    (he : Entry m a) (q : Lantern.Reference.Address) (hq : q ∈ dataBytes e true (footprint e m a)) :
    Within a.out 8 q := by
  have h := (List.mem_filter.mp hq).1
  by_cases hlt : total m a < 2 ^ 64
  · rw [footprint, ite_eq_left hlt] at h
    change q ∈ (DataAccess.mk true (addr a.out) 8).addresses ++ [] at h
    rw [List.append_nil] at h
    obtain ⟨j,hj,rfl⟩ := List.mem_map.mp h
    exact addr_within_sub he.outFits (by decide : 0 + 8 ≤ 8) (List.mem_range.mp hj)
  · rw [footprint, ite_eq_right hlt] at h
    exact (List.not_mem_nil h).elim

private theorem noCalls (e : Env) (m : Lantern.Reference.Memory) (a : Args) :
    calls e (footprint e m a) = [] := by
  by_cases h : total m a < 2 ^ 64 <;> simp only [footprint, h, ite_true, ite_false] <;> rfl

attribute [local irreducible] result

private theorem guarantees (e : Env) (m : Lantern.Reference.Memory) (a : Args)
    (t : State) (evs : List Event)
    (postOk : result m a (get t 0).toNat t.mem.read8)
    (frame : ∀ p, ¬spec.writable m a p → t.mem.read8 p = m p)
    (hw : ∀ p ∈ dataBytes e true evs, Within a.out 8 p)
    (hr : ∀ p ∈ dataBytes e false evs, Readable a p)
    (hc : calls e evs = []) (hs : stackUse e evs ≤ 0) (hn : evs.length ≤ 22) :
    spec.Guarantees .arm64 stepBound (stack e) m a (project e t evs) := by
  refine ⟨postOk, fun p h => Or.inl (hw p h), fun p h => Or.inl (hr p h),
    fun p h _ _ => frame p h, fun _ _ h => h.elim, fun _ => rfl, ?_, hs, hn, rfl⟩
  intro c hh
  change c ∈ calls e evs at hh
  rw [hc] at hh
  exact (List.not_mem_nil hh).elim

attribute [local irreducible] total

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
  · change (footprint e m a).length ≤ 22
    by_cases hlt : total m a < 2 ^ 64 <;> simp [footprint, hlt]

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
  have hs₁ := (publicFields he₁ hmem).2
  rcases hp with ⟨hb, hz, _, hk, _, hs, _⟩
  have hd (w : Bool) : dataBytes e₁ w (footprint e₁ m₁ a) = dataBytes e₂ w (footprint e₂ m₂ a) := by
    simp only [dataBytes, footprint, hs₁, List.map_cons, List.map_nil, atStep, pcAt, stack, image, hb, hz, hk, hs]
    by_cases hl : total m₂ a < 2 ^ 64 <;> simp only [hl, ite_true, ite_false, List.map_cons,
      List.map_nil, atStep, pcAt, hb, hs]
  refine projectEq e₁ e₂ f₁ f₂ (footprint e₁ m₁ a) (footprint e₂ m₂ a) hd ?_ ?_
  · exact (noCalls e₁ m₁ a).trans (noCalls e₂ m₂ a).symm
  · change (footprint e₁ m₁ a).length = (footprint e₂ m₂ a).length
    simp only [footprint, List.length_append, List.length_map, hs₁]

def controlExecution (e : Env) (f : State) (pcs : List Lantern.Reference.Address) : Prop :=
  ∃ trace, DWalk e.prog e.mkEvent 0 e.state f trace ∧ pcs = trace.map Event.pc

abbrev ControlTrace := Lantern.Reference.NodeEth1Period.ControlTrace machine controlExecution

theorem controlTrace : ControlTrace := by
  intro e₁ e₂ m₁ m₂ a f₁ f₂ pcs₁ pcs₂ he₁ he₂ ha₁ ha₂ hp hmem ex₁ ex₂
  obtain ⟨_, hw₁, _⟩ := execution e₁ m₁ a he₁ ha₁
  obtain ⟨_, hw₂, _⟩ := execution e₂ m₂ a he₂ ha₂
  obtain ⟨t₁, hx₁, rfl⟩ := ex₁
  obtain ⟨t₂, hx₂, rfl⟩ := ex₂
  rw [(DWalk.unique hx₁ hw₁).2, (DWalk.unique hx₂ hw₂).2]
  have heq := (publicFields he₁ hmem).2
  simp only [footprint, heq, List.map_cons, List.map_nil, atStep, pcAt, hp.1, hp.2.2.2.2.2.1]
  by_cases hl : total m₂ a < 2 ^ 64 <;>
    simp only [hl, ite_true, ite_false, List.map_cons, List.map_nil, atStep, pcAt, hp.1, hp.2.2.2.2.2.1]

private def sampleArgs : Args := ⟨.mainnet, 0x2000038, 0x2000080, 0x20000c0, 0x2100000⟩
private def sampleBase : Lantern.Reference.Address := 0x37b040
private def sampleProg : Program := .ofWords sampleBase (words .mainnet).toList
private def sampleData (q : Lantern.Reference.Address) : BitVec 8 :=
  if q = 0x2000038 then 88 else 0
private def sampleMem : Arm64.Memory := {
  cells := fun p => if sampleBase.toNat ≤ p.toNat ∧ p.toNat < sampleBase.toNat + 88 then
    some (some Perm.rx, (sampleProg).code[(p - sampleBase).toNat]!)
    else some (some Perm.rw, sampleData p)
}
private def sampleEnv : Env := {
  state := {
    pc := sampleBase
    sp := 0x3000000
    regs := (((RegFile.empty.write 0 (addr sampleArgs.slot)).write 1 (addr sampleArgs.duration)).write 2 (addr sampleArgs.genesis)).write 3 (addr sampleArgs.out)
    mem := (sampleMem)
    status := .Running
  }
  prog := (sampleProg)
  base := sampleBase
  textBytes := 88
  calleeName := fun _ => ""
  mkEvent := event
  stackBytes := 0
  entryOffset := 0
}

private theorem sampleLoaded : (sampleProg).CodeLoaded (sampleMem) := by
  unfold Program.CodeLoaded
  refine ⟨by decide, by decide, ?_⟩
  intro i hi
  change i < 88 at hi
  have hp : (sampleBase + addr i).toNat = 0x37b040 + i := by
    rw [BitVec.toNat_add, BitVec.toNat_ofNat, show sampleBase.toNat = 0x37b040 from rfl,
      Nat.mod_eq_of_lt (by omega : i < 2 ^ 64), Nat.mod_eq_of_lt (by omega)]
  have hi' : (sampleBase + addr i - sampleBase).toNat = i := by
    rw [show sampleBase + addr i - sampleBase = addr i by bv_omega]
    rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]
  have hc : (sampleMem).cells (sampleBase + addr i) = some (some Perm.rx, (sampleProg).code[i]) := by
    simp only [sampleMem, hp, show sampleBase.toNat = 0x37b040 from rfl, hi']
    rw [ite_eq_left (by omega : 0x37b040 ≤ 0x37b040 + i ∧ 0x37b040 + i < 0x37b040 + 88),
      getElem!_pos (sampleProg).code i hi]
  change (sampleMem).read8 (sampleBase + addr i) = _ ∧ (sampleMem).perm (sampleBase + addr i) = some Perm.rx ∧
    (sampleMem).isLazyFree (sampleBase + addr i) = false
  simp [Arm64.Memory.read8, Arm64.Memory.perm, Arm64.Memory.isLazyFree, hc] <;> exact ⟨rfl, rfl⟩

private theorem samplePerm (q : Lantern.Reference.Address) (hq : 0x37b040 + 88 ≤ q.toNat) :
    (sampleMem).canRead q 1 = true ∧ (sampleMem).canWrite q 1 = true := by
  have hc : (sampleMem).cells q = some (some Perm.rw, sampleData q) := by
    change (if 0x37b040 ≤ q.toNat ∧ q.toNat < 0x37b040 + 88 then _ else _) = _
    rw [ite_eq_right (by omega : ¬(0x37b040 ≤ q.toNat ∧ q.toNat < 0x37b040 + 88))]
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
      change 0x37b040 ≤ q.toNat ∧ q.toNat < 0x37b040 + 88 at h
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

end Lantern.ARM64.NodeEth1Period
