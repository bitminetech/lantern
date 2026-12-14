import LanternReference.GetMaxPayloadGasLimit
import LanternReference.BlockBodyOperationLimits
import LanternModels.ARM64.lantern_verify_block_body_operation_limitsImage
import LanternProofs.ARM64.lantern_app_store_slot.Loop

namespace Lantern.ARM64.lantern_verify_block_body_operation_limits

open Arm64 Lantern.Contract Lantern.Models Lantern.Models.ARM64
open Lantern.Reference Lantern.Reference.BlockBodyOperationLimits
open Lantern.Proofs.ARM64.Contract Lantern.Proofs.ARM64.Helpers Lantern.Proofs.ARM64.Helpers.Mem
open Lantern.Proofs.ARM64.lantern_app_store_slot
  (r get put load movZ regOp retInst event loadStep movZStep immOp subResult cmpStep subC subZ addRegStep subRegStep retStep
    getPutSame getPutOther getNext getPc pcAt advancePcAt pcForward)

set_option linter.unusedSimpArgs false
set_option maxHeartbeats 3500000
set_option maxRecDepth 8192


abbrev stepBound (_ : Lantern.Reference.Memory) (_ : Args) : Nat := 30
def words : Preset → Array (BitVec 32)
  | .mainnet => lantern_verify_block_body_operation_limits.words0
  | .minimal => lantern_verify_block_body_operation_limits.words1
private def readField (dst base : Nat) (off : BitVec 64) : Instr :=
  .ldr .W64 .X64 false (r dst) (.Offset (r base) off)

def instrs : Preset → Array Instr
  | .mainnet => #[
      readField 9 0 216, movZ 10 16, regOp .SUBS .xzr (r 9) (r 10), .bCond .HI 108,
      readField 9 0 232, movZ 10 1, regOp .SUBS .xzr (r 9) (r 10), .bCond .HI 92,
      readField 9 0 248, movZ 10 8, regOp .SUBS .xzr (r 9) (r 10), .bCond .HI 76,
      readField 9 0 264, movZ 10 0, regOp .SUBS .xzr (r 9) (r 10), .bCond .HI 60,
      readField 9 0 280, movZ 10 16, regOp .SUBS .xzr (r 9) (r 10), .bCond .HI 44,
      readField 9 0 456, movZ 10 16, regOp .SUBS .xzr (r 9) (r 10), .bCond .HI 28,
      readField 9 0 488, movZ 10 4, regOp .SUBS .xzr (r 9) (r 10), .bCond .HI 12,
      movZ 0 0, retInst, movZ 0 45, retInst]
  | .minimal => #[
      readField 9 0 216, movZ 10 16, regOp .SUBS .xzr (r 9) (r 10), .bCond .HI 108,
      readField 9 0 232, movZ 10 1, regOp .SUBS .xzr (r 9) (r 10), .bCond .HI 92,
      readField 9 0 248, movZ 10 8, regOp .SUBS .xzr (r 9) (r 10), .bCond .HI 76,
      readField 9 0 264, movZ 10 0, regOp .SUBS .xzr (r 9) (r 10), .bCond .HI 60,
      readField 9 0 280, movZ 10 16, regOp .SUBS .xzr (r 9) (r 10), .bCond .HI 44,
      readField 9 0 400, movZ 10 16, regOp .SUBS .xzr (r 9) (r 10), .bCond .HI 28,
      readField 9 0 432, movZ 10 4, regOp .SUBS .xzr (r 9) (r 10), .bCond .HI 12,
      movZ 0 0, retInst, movZ 0 45, retInst]

theorem decoded (pr : Preset) (i : Fin 32) :
    decode (words pr)[i.val]! = some (instrs pr)[i.val]! := by cases pr <;> decide +revert

theorem wordCount (pr : Preset) : (words pr).size = 32 := by cases pr <;> decide

def program (e : Env) (pr : Preset) : Program := .ofWords e.base (words pr).toList

structure Image (e : Env) (pr : Preset) : Prop where
  offset : e.entryOffset = 0
  size : e.textBytes = 128
  prog : e.prog = program e pr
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


private theorem fetch {e : Env} {pr : Preset} (h : Image e pr) {s : State}
    (placed : e.prog.CodeLoaded s.mem) {i : Nat} (pc : s.pc = pcAt e i) (lt : i < 32)
    {ins : Instr} (eq : (instrs pr)[i]! = ins) :
    e.prog.fetchMem s.mem s.pc = some ins := by
  rw [h.prog] at placed ⊢
  have ix : i < (words pr).size := by rw [wordCount]; assumption
  rw [pc, pcAt, program, fetch_word_at _ _ _ placed ⟨i, by simpa using ix⟩, ← eq]
  simpa only [getElem!_pos (words pr) i ix] using decoded pr ⟨i, lt⟩

private theorem getPS (s : State) (p : PState) (i : Nat) : get (s.setPState p) i = get s i := rfl

private theorem loadField (p : Program) (s : State) (dst base : Nat) (off : BitVec 64)
    (hc : s.mem.canRead (get s base + off) 8 = true) :
    p.evalInst (readField dst base off) s =
      (put s dst (s.mem.read64 (get s base + off))).advancePC := by
  change s.mem.canRead (s.readReg64 (.gpr (BitVec.ofNat 5 base)) + off) 8 = true at hc
  simp [Program.evalInst, execInstWithSvc, readField, execLdr, checkAddrSPAligned, checkRegSPAligned,
    evalAddrMode, AddrMode.baseReg, MemWidth.bytes, Memory.readSized, argReg, hc]
  <;> rfl

private theorem uintRead (e : Env) {m : Lantern.Reference.Memory} {a : Args}
    (ha : admitted e m a) (p : Nat) : e.state.mem.read64 (addr p) = addr (u64At m p) := by
  apply BitVec.eq_of_toNat_eq
  rw [read64_toNat_eq_u64At _ _ ha.2.memory, BitVec.toNat_ofNat,
    Nat.mod_eq_of_lt (SeenSize.u64At_lt m p)]

private abbrev Fragment (e : Env) (s t : State) (ev : Event) : Prop :=
  ∀ f events, DWalk e.prog e.mkEvent 0 t f events → DWalk e.prog e.mkEvent 0 s f (ev :: events)


private theorem one {e : Env} {s t : State} {ev : Event} {i : Nat} {ins : Instr} {pr : Preset}
    (hi : Image e pr) (hc : e.prog.CodeLoaded s.mem) (hr : s.status = .Running)
    (hp : s.pc = pcAt e i) (lt : i < 32) (eq : (instrs pr)[i]! = ins)
    (noRet : isReturn ins = false) (noCall : isCall ins = false)
    (step : e.prog.evalInst ins s = t)
    (observed : event ins s = ev) : Fragment e s t ev := by
  intro f events walk
  have hw := dwalk_flat_step (prog := e.prog) (mkEv := e.mkEvent) (t := f) (evs := events)
    hr (fetch hi hc hp lt eq) noRet noCall
  rw [step, show e.mkEvent ins s = ev by rw [hi.mkEvent, observed]] at hw
  exact hw walk

private structure Ready (e : Env) (a : Args) (i : Nat) (s : State) : Prop where
  pc : s.pc = pcAt e i
  running : s.status = .Running
  mem : s.mem = e.state.mem
  sp : s.sp = e.state.sp
  fp : floatingState s = floatingState e.state
  arg : get s 0 = addr a.view
  saved : ∀ k, 18 ≤ k → k ≤ 30 → get s k = get e.state k

def quiet (e : Env) (i : Nat) : Event := ⟨pcAt e i, e.state.sp, [], none⟩

def finishLog (e : Env) (i : Nat) := [quiet e i, quiet e (i+1)]

def logSteps (e : Env) (m : Lantern.Reference.Memory) (v : Nat) :
    Nat → List (Nat × Nat) → List Event
  | i, [] => finishLog e i
  | i, (d,k)::xs =>
      ⟨pcAt e i, e.state.sp, [⟨false, addr (v + d), 8⟩], none⟩ ::
      quiet e (i+1) :: quiet e (i+2) :: quiet e (i+3) ::
      (if k < u64At m (v+d) then finishLog e 30 else logSteps e m v (i+4) xs)

private def Runs (e : Env) (s : State) (n : Nat) (log : List Event) : Prop :=
  ∃ f, DWalk e.prog e.mkEvent 0 s f log ∧ machine.returned e f ∧
    (get f 0).toNat = n ∧ f.mem = e.state.mem

private theorem apartReg {k j : Nat} (lo : 18 ≤ k) (hi : k ≤ 30) (small : j < 18) :
    BitVec.ofNat 5 k ≠ BitVec.ofNat 5 j := by
  intro heq
  have h := congrArg BitVec.toNat heq
  simp only [BitVec.toNat_ofNat] at h
  omega

private theorem finish {e : Env} {m : Lantern.Reference.Memory} {a : Args} {i : Nat}
    (ha : admitted e m a) (k : BitVec 16) (bound : i+1 < 32)
    (move : (instrs a.preset)[i]! = movZ 0 k)
    (last : (instrs a.preset)[i+1]! = retInst)
    (s : State) (h : Ready e a i s) : Runs e s k.toNat (finishLog e i) := by
  let u := (put s 0 (k.zeroExtend 64)).advancePC
  let f := u.setPC (ret e)
  have loaded : e.prog.CodeLoaded s.mem := h.mem.symm ▸ ha.2.loaded
  have saved (j : Nat) (lo : 18 ≤ j) (up : j ≤ 30) : get u j = get e.state j := by
    simp only [u, getNext, getPutOther _ _ _ _ (apartReg lo up (by decide : 0 < 18)), h.saved j lo up]
  have step : e.prog.evalInst retInst u = f := by
    rw [retStep, saved 30 (by decide) (by decide)]
    rfl
  have endStep := DWalk.last (s := u) (prog := e.prog) (mkEv := e.mkEvent) h.running
    (fetch (s := u) ha.1 loaded (advancePcAt (s := put s 0 (k.zeroExtend 64)) h.pc) bound last)
    (by rfl) (by rw [step]; exact h.running)
  have endObs : e.mkEvent retInst u = quiet e (i+1) := by
    rw [ha.1.mkEvent]
    exact Event.mk.injEq .. |>.mpr ⟨advancePcAt (s := put s 0 (k.zeroExtend 64)) h.pc, h.sp, rfl, rfl⟩
  rw [step, endObs] at endStep
  have obs : event (movZ 0 k) s = quiet e i := Event.mk.injEq .. |>.mpr ⟨h.pc,h.sp,rfl,rfl⟩
  have walk := one ha.1 loaded h.running h.pc (by omega) move (by rfl) (by rfl)
    (movZStep e.prog s 0 k) obs _ _ endStep
  refine ⟨f,walk,⟨⟨rfl,h.sp,?_,?_⟩,h.fp⟩,?_,h.mem⟩
  · intro j lo up
    exact saved j (by omega) (by omega)
  · exact saved 18 (by decide) (by decide)
  · simp only [f, u, getPc, getNext, getPutSame _ 0 _ (by decide), BitVec.toNat_setWidth]
    exact Nat.mod_eq_of_lt (by have := k.isLt; omega)

private theorem high (x y : BitVec 64) :
    ConditionHolds .HI (AddWithCarry64 x (~~~y) true).2 = decide (y.toNat < x.toNat) := by
  simp only [ConditionHolds, subC, subZ]
  apply Bool.eq_iff_iff.mpr
  simp only [Bool.and_eq_true, decide_eq_true_eq, Bool.not_eq_true', beq_eq_false_iff_ne]
  bv_omega


private def Chain (e : Env) (m : Lantern.Reference.Memory) (a : Args)
    (i : Nat) (xs : List (Nat × Nat)) : Prop :=
  ∀ s, Ready e a i s → Runs e s (check m a.view xs) (logSteps e m a.view i xs)

private theorem compareNext {e : Env} {m : Lantern.Reference.Memory} {a : Args}
    (he : Entry m a) (ha : admitted e m a)
    (reject : ∀ s, Ready e a 30 s → Runs e s Status.GOSSIP_REJECT (finishLog e 30))
    (i d : Nat) (k : BitVec 16) (delta : BitVec 64) (xs : List (Nat × Nat))
    (fits : d + 8 ≤ extent a.preset) (bound : i+3 < 32)
    (jump : addr (4 * (i+3)) + delta = addr (4 * 30))
    (op0 : (instrs a.preset)[i]! = readField 9 0 (addr d))
    (op1 : (instrs a.preset)[i+1]! = movZ 10 k)
    (op2 : (instrs a.preset)[i+2]! = regOp .SUBS .xzr (r 9) (r 10))
    (op3 : (instrs a.preset)[i+3]! = .bCond .HI delta)
    (next : Chain e m a (i+4) xs) : Chain e m a i ((d,k.toNat)::xs) := by
  intro s h
  let x := addr (u64At m (a.view + d))
  let y := k.zeroExtend 64
  let b := (put s 9 x).advancePC
  let c := (put b 10 y).advancePC
  let t := (c.setPState (AddWithCarry64 x (~~~y) true).2).advancePC
  have loaded : e.prog.CodeLoaded s.mem := h.mem.symm ▸ ha.2.loaded
  have whereArg : get s 0 + addr d = addr (a.view + d) := by
    rw [h.arg]; exact (BitVec.ofNat_add ..).symm
  have perm : s.mem.canRead (get s 0 + addr d) 8 = true := by
    rw [whereArg, h.mem]
    exact canRead8_of_canRead1 _ _ (fun _ hj => ha.2.readPerm _ (addr_within_sub he.viewFit fits hj))
  have getB : e.prog.evalInst (readField 9 0 (addr d)) s = b := by
    rw [loadField _ _ _ _ _ perm, whereArg, h.mem, uintRead e ha]
  have pcB : b.pc = pcAt e (i+1) := advancePcAt (s := put s 9 x) h.pc
  have pcC : c.pc = pcAt e (i+2) := advancePcAt (s := put b 10 y) pcB
  have pcT : t.pc = pcAt e (i+3) :=
    advancePcAt (s := c.setPState (AddWithCarry64 x (~~~y) true).2) pcC
  have getT : e.prog.evalInst (regOp .SUBS .xzr (r 9) (r 10)) c = t := by
    rw [cmpStep]
    simp (config := {decide := true}) only [t,c,b,getNext,getPutOther,getPutSame]
  have saved (j : Nat) (lo : 18 ≤ j) (up : j ≤ 30) : get t j = get e.state j := by
    simp only [t, c, b, getNext, getPS,
      getPutOther _ _ _ _ (apartReg lo up (by decide : 9 < 18)),
      getPutOther _ _ _ _ (apartReg lo up (by decide : 10 < 18)), h.saved j lo up]
  have arg : get t 0 = addr a.view := by
    simp (config := {decide := true}) only [t,c,b,getNext,getPS,getPutOther,h.arg]
  have first : Fragment e s b ⟨pcAt e i,e.state.sp,[⟨false,addr (a.view+d),8⟩],none⟩ :=
    one ha.1 loaded h.running h.pc (by omega) op0 (by rfl) (by rfl) getB
      (Event.mk.injEq .. |>.mpr ⟨h.pc,h.sp,congrArg (fun p => [DataAccess.mk false p 8]) whereArg,rfl⟩)
  have second : Fragment e b c (quiet e (i+1)) :=
    one (s := b) ha.1 loaded h.running pcB (by omega) op1 (by rfl) (by rfl) (movZStep e.prog b 10 k)
      (Event.mk.injEq .. |>.mpr ⟨pcB,h.sp,rfl,rfl⟩)
  have third : Fragment e c t (quiet e (i+2)) :=
    one (s := c) ha.1 loaded h.running pcC (by omega) op2 (by rfl) (by rfl) getT
      (Event.mk.injEq .. |>.mpr ⟨pcC,h.sp,rfl,rfl⟩)
  have fourth : Fragment e t (e.prog.evalInst (.bCond .HI delta) t) (quiet e (i+3)) :=
    one (s := t) ha.1 loaded h.running pcT bound op3 (by rfl) (by rfl) rfl
      (Event.mk.injEq .. |>.mpr ⟨pcT,h.sp,rfl,rfl⟩)
  have cond : ConditionHolds .HI t.pstate = decide (k.toNat < u64At m (a.view+d)) := by
    have hx : x.toNat = u64At m (a.view+d) := Nat.mod_eq_of_lt (SeenSize.u64At_lt _ _)
    have hy : y.toNat = k.toNat := by
      simp only [y, BitVec.toNat_setWidth]; exact Nat.mod_eq_of_lt (by have := k.isLt; omega)
    rw [← hx, ← hy]; exact high x y
  have branchStep : e.prog.evalInst (.bCond .HI delta) t =
      if k.toNat < u64At m (a.view+d) then t.setPC (t.pc+delta) else t.advancePC := by
    change (if ConditionHolds .HI t.pstate then t.setPC (t.pc + delta) else t.advancePC) = _
    simp only [cond, decide_eq_true_eq]
  rw [branchStep] at fourth
  rw [logSteps, check]
  by_cases excess : k.toNat < u64At m (a.view+d)
  · rw [ite_eq_left excess] at fourth
    rw [ite_eq_left excess, ite_eq_left excess]
    obtain ⟨f,walk,post⟩ := reject _ ⟨pcForward pcT delta jump,h.running,h.mem,h.sp,h.fp,arg,saved⟩
    exact ⟨f,first _ _ (second _ _ (third _ _ (fourth _ _ walk))),post⟩
  · rw [ite_eq_right excess] at fourth
    rw [ite_eq_right excess, ite_eq_right excess]
    obtain ⟨f,walk,post⟩ := next _ ⟨advancePcAt pcT,h.running,h.mem,h.sp,h.fp,arg,saved⟩
    exact ⟨f,first _ _ (second _ _ (third _ _ (fourth _ _ walk))),post⟩

def footprint (e : Env) (m : Lantern.Reference.Memory) (a : Args) :=
  logSteps e m a.view 0 (tests a.preset)

theorem execution (e : Env) (m : Lantern.Reference.Memory) (a : Args)
    (he : Entry m a) (ha : admitted e m a) :
    Runs e e.state (ref m a) (footprint e m a) := by
  rw [ref_eq]
  have init : Ready e a 0 e.state :=
    ⟨by simpa [pcAt, ha.1.offset] using ha.2.pc, ha.2.running, rfl, rfl, rfl,
      ha.2.argRegs 0 (by simp [argsList]), fun _ _ _ => rfl⟩
  suffices h : Chain e m a 0 (tests a.preset) from h e.state init
  have reject : ∀ s, Ready e a 30 s → Runs e s Status.GOSSIP_REJECT (finishLog e 30) :=
    finish ha 45 (by decide) (by cases a.preset <;> rfl) (by cases a.preset <;> rfl)
  have done : Chain e m a 28 [] :=
    finish ha 0 (by decide) (by cases a.preset <;> rfl) (by cases a.preset <;> rfl)
  obtain ⟨pr,view⟩ := a
  cases pr
  · have c6 := compareNext he ha reject 24 488 4 12 _ (by change 488 + 8 ≤ extent .mainnet; decide) (by decide) (by decide) rfl rfl rfl rfl done
    have c5 := compareNext he ha reject 20 456 16 28 _ (by change 456 + 8 ≤ extent .mainnet; decide) (by decide) (by decide) rfl rfl rfl rfl c6
    have c4 := compareNext he ha reject 16 280 16 44 _ (by change 280 + 8 ≤ extent .mainnet; decide) (by decide) (by decide) rfl rfl rfl rfl c5
    have c3 := compareNext he ha reject 12 264 0 60 _ (by change 264 + 8 ≤ extent .mainnet; decide) (by decide) (by decide) rfl rfl rfl rfl c4
    have c2 := compareNext he ha reject 8 248 8 76 _ (by change 248 + 8 ≤ extent .mainnet; decide) (by decide) (by decide) rfl rfl rfl rfl c3
    have c1 := compareNext he ha reject 4 232 1 92 _ (by change 232 + 8 ≤ extent .mainnet; decide) (by decide) (by decide) rfl rfl rfl rfl c2
    have c0 := compareNext he ha reject 0 216 16 108 _ (by change 216 + 8 ≤ extent .mainnet; decide) (by decide) (by decide) rfl rfl rfl rfl c1
    exact c0
  · have c6 := compareNext he ha reject 24 432 4 12 _ (by change 432 + 8 ≤ extent .minimal; decide) (by decide) (by decide) rfl rfl rfl rfl done
    have c5 := compareNext he ha reject 20 400 16 28 _ (by change 400 + 8 ≤ extent .minimal; decide) (by decide) (by decide) rfl rfl rfl rfl c6
    have c4 := compareNext he ha reject 16 280 16 44 _ (by change 280 + 8 ≤ extent .minimal; decide) (by decide) (by decide) rfl rfl rfl rfl c5
    have c3 := compareNext he ha reject 12 264 0 60 _ (by change 264 + 8 ≤ extent .minimal; decide) (by decide) (by decide) rfl rfl rfl rfl c4
    have c2 := compareNext he ha reject 8 248 8 76 _ (by change 248 + 8 ≤ extent .minimal; decide) (by decide) (by decide) rfl rfl rfl rfl c3
    have c1 := compareNext he ha reject 4 232 1 92 _ (by change 232 + 8 ≤ extent .minimal; decide) (by decide) (by decide) rfl rfl rfl rfl c2
    have c0 := compareNext he ha reject 0 216 16 108 _ (by change 216 + 8 ≤ extent .minimal; decide) (by decide) (by decide) rfl rfl rfl rfl c1
    exact c0

private def Bounded (a : Args) (xs : List (Nat × Nat)) :=
  ∀ x ∈ xs, x.1 + 8 ≤ extent a.preset

private theorem inBounds (a : Args) : Bounded a (tests a.preset) := by
  unfold Bounded
  cases a.preset <;> decide

private structure Safe (e : Env) (a : Args) (l : List Event) (fuel : Nat) : Prop where
  sp : ∀ ev ∈ l, ev.low = e.state.sp
  silent : calls e l = []
  reads : ∀ x ∈ l.flatMap Event.accesses,
    ∃ d, d + 8 ≤ extent a.preset ∧ x = ⟨false,addr (a.view+d),8⟩
  steps : l.length ≤ fuel

private theorem safe (e : Env) (m : Lantern.Reference.Memory) (a : Args)
    (xs : List (Nat × Nat)) (j : Nat) (ok : Bounded a xs) :
    Safe e a (logSteps e m a.view j xs) (4 * xs.length + 2) := by
  induction xs generalizing j with
  | nil => constructor <;> simp [logSteps,finishLog,quiet,calls]
  | cons x xs ih =>
    obtain ⟨d,k⟩ := x
    have fit : d + 8 ≤ extent a.preset := ok (d,k) (by simp)
    have tail := ih (j+4) (fun z hz => ok z (List.mem_cons_of_mem _ hz))
    rw [logSteps]
    split
    · refine ⟨?_,rfl,?_,?_⟩
      · simp [quiet,finishLog]
      · simp only [quiet,finishLog,List.flatMap_cons,List.flatMap_nil,List.append_nil,
          List.nil_append,List.mem_singleton]
        intro x hx
        exact ⟨d,fit,hx⟩
      · simp [finishLog]; omega
    · refine ⟨?_,tail.silent,?_,?_⟩
      · intro ev h
        simp only [List.mem_cons] at h
        rcases h with rfl | rfl | rfl | rfl | h <;> first | rfl | exact tail.sp _ h
      · intro x h
        simp only [List.flatMap_cons,quiet,List.nil_append,List.cons_append,List.mem_cons] at h
        rcases h with eq | h
        · exact ⟨d,fit,eq⟩
        · exact tail.reads _ h
      · simp only [List.length_cons]; have := tail.steps; omega

private theorem safety (e : Env) (m : Lantern.Reference.Memory) (a : Args) :
    Safe e a (footprint e m a) (stepBound m a) := by
  have bound : 4 * (tests a.preset).length + 2 = stepBound m a := by
    unfold stepBound; cases a.preset <;> decide
  rw [← bound]
  exact safe _ _ _ _ _ (inBounds a)

private theorem access {e : Env} {m : Lantern.Reference.Memory} {a : Args} (he : Entry m a)
    (w : Bool) (q : Lantern.Reference.Address) (h : q ∈ dataBytes e w (footprint e m a)) :
    w = false ∧ Within a.view (extent a.preset) q := by
  obtain ⟨x,hx,hq⟩ := List.mem_flatMap.mp (List.mem_filter.mp h).1
  obtain ⟨hx,hw⟩ := List.mem_filter.mp hx
  obtain ⟨d,hd,rfl⟩ := (safety e m a).reads _ hx
  obtain ⟨j,hj,rfl⟩ := List.mem_map.mp hq
  exact ⟨(beq_iff_eq.mp hw).symm,addr_within_sub he.viewFit hd (List.mem_range.mp hj)⟩

theorem equal : spec.Equal .arm64 stepBound machine := by
  intro e m a he ha
  obtain ⟨t,walk,retOk,status,mem⟩ := execution e m a he ha
  refine ⟨⟨t, project e t (footprint e m a), footprint e m a, walk, rfl⟩, ?_⟩
  intro f run ex
  obtain ⟨trace, hw, rfl⟩ := ex
  obtain ⟨rfl,rfl⟩ := DWalk.unique hw walk
  have kept : f.mem.read8 = m := by rw [mem]; exact funext ha.2.memory
  have safeRun := safety e m a
  refine ⟨⟨⟨status,kept⟩, ?_, ?_, fun q _ _ _ => congrFun kept q,
    fun _ _ h => h.elim, fun _ => rfl, ?_, ?_, safeRun.steps, rfl⟩, retOk⟩
  · intro q hq
    exact Bool.noConfusion (access (e := e) he true q hq).1
  · intro q hq
    exact Or.inl (access (e := e) he false q hq).2
  · intro c hc
    change c ∈ calls e (footprint e m a) at hc
    rw [safeRun.silent] at hc
    exact (List.not_mem_nil hc).elim
  · exact Nat.le_of_eq (stackUse_eq_zero_of_sp e _ safeRun.sp)

private theorem sameLog {e₁ e₂ : Env} {m₁ m₂ : Lantern.Reference.Memory} {a : Args}
    (he : Entry m₁ a) (hp : SamePublic e₁ e₂)
    (hm : ∀ p, spec.readable m₁ a p → ¬spec.secret m₁ a p → m₁ p = m₂ p) :
    footprint e₁ m₁ a = footprint e₂ m₂ a := by
  suffices h : ∀ xs, Bounded a xs → ∀ i,
      logSteps e₁ m₁ a.view i xs = logSteps e₂ m₂ a.view i xs from h _ (inBounds a) 0
  intro xs
  induction xs with
  | nil => intro ok i; simp [logSteps,finishLog,quiet,pcAt,hp.1,hp.2.2.2.2.2.1]
  | cons x xs ih =>
    intro ok i
    obtain ⟨d,k⟩ := x
    have fit : d + 8 ≤ extent a.preset := ok (d,k) (by simp)
    have word : u64At m₁ (a.view+d) = u64At m₂ (a.view+d) := by
      apply GetMaxPayloadGasLimit.u64At_congr
      intro j hj
      apply hm _ _ (fun h => h)
      rw [show addr (a.view+d+j) = addr (a.view+d) + addr j from BitVec.ofNat_add ..]
      exact addr_within_sub he.viewFit fit hj
    have rest := ih (fun z hz => ok z (List.mem_cons_of_mem _ hz)) (i+4)
    simp only [logSteps,word,rest,quiet,finishLog,pcAt,hp.1,hp.2.2.2.2.2.1]

theorem publicTrace : spec.PublicTrace (machine) := by
  intro e₁ e₂ m₁ m₂ a f₁ f₂ run₁ run₂ he₁ he₂ ha₁ ha₂ hp hm ex₁ ex₂
  obtain ⟨_, hw₁, _⟩ := execution e₁ m₁ a he₁ ha₁
  obtain ⟨_, hw₂, _⟩ := execution e₂ m₂ a he₂ ha₂
  obtain ⟨t₁, hx₁, rfl⟩ := ex₁
  obtain ⟨t₂, hx₂, rfl⟩ := ex₂
  rw [(DWalk.unique hx₁ hw₁).2, (DWalk.unique hx₂ hw₂).2]

  have same := sameLog he₁ hp hm
  have hd (w : Bool) : dataBytes e₁ w (footprint e₁ m₁ a) = dataBytes e₂ w (footprint e₂ m₂ a) := by
    simp only [same,dataBytes,stack,image,hp.1,hp.2.1,hp.2.2.2.1,hp.2.2.2.2.2.1]
  exact ⟨hd false,hd true,(safety e₁ m₁ a).silent.trans (safety e₂ m₂ a).silent.symm,
    rfl,congrArg List.length same⟩

def controlExecution (e : Env) (f : State) (pcs : List Lantern.Reference.Address) : Prop :=
  ∃ trace, DWalk e.prog e.mkEvent 0 e.state f trace ∧ pcs = trace.map Event.pc

abbrev ControlTrace := Lantern.Reference.BlockBodyOperationLimits.ControlTrace machine controlExecution

theorem controlTrace : ControlTrace := by
  intro e₁ e₂ m₁ m₂ a f₁ f₂ pcs₁ pcs₂ he₁ he₂ ha₁ ha₂ hp hm ex₁ ex₂
  obtain ⟨_, hw₁, _⟩ := execution e₁ m₁ a he₁ ha₁
  obtain ⟨_, hw₂, _⟩ := execution e₂ m₂ a he₂ ha₂
  obtain ⟨t₁, hx₁, rfl⟩ := ex₁
  obtain ⟨t₂, hx₂, rfl⟩ := ex₂
  rw [(DWalk.unique hx₁ hw₁).2, (DWalk.unique hx₂ hw₂).2]
  exact congrArg (List.map Event.pc) (sameLog he₁ hp hm)

private def sampleArgs : Args := ⟨.mainnet, 0x2000038⟩
private def sampleBase : Lantern.Reference.Address := 0x37b040
private def sampleProg : Program := .ofWords sampleBase (words .mainnet).toList
private def sampleData (_q : Lantern.Reference.Address) : BitVec 8 :=
  0
private def sampleMem : Arm64.Memory := {
  cells := fun p => if sampleBase.toNat ≤ p.toNat ∧ p.toNat < sampleBase.toNat + 128 then
    some (some Perm.rx, (sampleProg).code[(p - sampleBase).toNat]!)
    else some (some Perm.rw, sampleData p)
}
private def sampleEnv : Env := {
  state := {
    pc := sampleBase
    sp := 0x3000000
    regs := RegFile.empty.write 0 (addr sampleArgs.view)
    mem := (sampleMem)
    status := .Running
  }
  prog := (sampleProg)
  base := sampleBase
  textBytes := 128
  calleeName := fun _ => ""
  mkEvent := event
  stackBytes := 0
  entryOffset := 0
}

private theorem sampleLoaded : (sampleProg).CodeLoaded (sampleMem) := by
  unfold Program.CodeLoaded
  refine ⟨by decide, by decide, ?_⟩
  intro i hi
  change i < 128 at hi
  have hp : (sampleBase + addr i).toNat = 0x37b040 + i := by
    rw [BitVec.toNat_add, BitVec.toNat_ofNat, show sampleBase.toNat = 0x37b040 from rfl,
      Nat.mod_eq_of_lt (by omega : i < 2 ^ 64), Nat.mod_eq_of_lt (by omega)]
  have hi' : (sampleBase + addr i - sampleBase).toNat = i := by
    rw [show sampleBase + addr i - sampleBase = addr i by bv_omega]
    rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]
  have hc : (sampleMem).cells (sampleBase + addr i) = some (some Perm.rx, (sampleProg).code[i]) := by
    simp only [sampleMem, hp, show sampleBase.toNat = 0x37b040 from rfl, hi']
    rw [ite_eq_left (by omega : 0x37b040 ≤ 0x37b040 + i ∧ 0x37b040 + i < 0x37b040 + 128),
      getElem!_pos (sampleProg).code i hi]
  change (sampleMem).read8 (sampleBase + addr i) = _ ∧ (sampleMem).perm (sampleBase + addr i) = some Perm.rx ∧
    (sampleMem).isLazyFree (sampleBase + addr i) = false
  simp [Arm64.Memory.read8, Arm64.Memory.perm, Arm64.Memory.isLazyFree, hc] <;> exact ⟨rfl, rfl⟩

private theorem samplePerm (q : Lantern.Reference.Address) (hq : 0x37b040 + 128 ≤ q.toNat) :
    (sampleMem).canRead q 1 = true ∧ (sampleMem).canWrite q 1 = true := by
  have hc : (sampleMem).cells q = some (some Perm.rw, sampleData q) := by
    change (if 0x37b040 ≤ q.toNat ∧ q.toNat < 0x37b040 + 128 then _ else _) = _
    rw [ite_eq_right (by omega : ¬(0x37b040 ≤ q.toNat ∧ q.toNat < 0x37b040 + 128))]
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
      | 0 => rfl
      | _ + 1 => change _ < 1 at hi; omega
    · intro q hq
      change 0x3000000 - 0 ≤ q.toNat ∧ q.toNat < 0x3000000 at hq
      omega
    · intro q hq; exact False.elim hq
    · intro q hq
      change 0x3000000 - 0 ≤ q.toNat ∧ q.toNat < 0x3000000 at hq
      omega
    · intro q hq
      change 0x2000038 ≤ q.toNat ∧ q.toNat < 0x2000038 + 512 at hq
      exact ((samplePerm) q (by omega)).1
    · intro q hq; exact False.elim hq

end Lantern.ARM64.lantern_verify_block_body_operation_limits
