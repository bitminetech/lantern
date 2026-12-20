import LanternReference.GetMaxPayloadGasLimit
import LanternReference.CommitteeFind
import LanternModels.ARM64.lantern_committee_findImage
import LanternProofs.ARM64.lantern_app_store_slot.Loop

namespace Lantern.ARM64.CommitteeFind

open Arm64 Lantern.Contract Lantern.Models Lantern.Models.ARM64
open Lantern.Reference Lantern.Reference.CommitteeFind
open Lantern.Proofs.ARM64.Contract Lantern.Proofs.ARM64.Helpers Lantern.Proofs.ARM64.Helpers.Mem
open Lantern.Proofs.ARM64.lantern_app_store_slot
  (r get put load movZ regOp retInst event loadStep movZStep immOp subResult cmpStep subC subZ addRegStep subRegStep retStep
    getPutSame getPutOther getNext getPc pcAt advancePcAt pcForward)

set_option linter.unusedSimpArgs false
set_option maxHeartbeats 2400000
set_option maxRecDepth 6144

private abbrev contract := spec


abbrev stepBound (_ : Lantern.Reference.Memory) (a : Args) : Nat := 64*a.count+8

abbrev words := lantern_committee_find.words0


private abbrev field (dst base : Nat) (off : BitVec 64) : Instr :=
  .ldr .W64 .X64 false (r dst) (.Offset (r base) off)
private abbrev absent : Instr := .moveWide .W64 .MOVN (r 9) 0 0
private def publish : Instr := .str .X64 (r 9) (.Offset (r 2) 0)

private abbrev tagDiff : Instr := .logicalShift .W64 .EOR (r 10) (r 10) (r 11) .LSL 0
private abbrev stateDiff : Instr := .logicalShift .W64 .EOR (r 11) (r 11) (r 12) .LSL 0
private abbrev combine : Instr := .logicalShift .W64 .ORR (r 10) (r 10) (r 11) .LSL 0

def instrs : Array Instr :=
  #[movZ 9 0, field 10 1 16, regOp .SUBS .xzr (r 9) (r 10), .bCond .CS 248,
    field 10 0 0, field 11 1 0, tagDiff, field 11 0 8, field 12 1 8, stateDiff, combine,
    field 11 0 24, field 12 1 24, stateDiff, combine,
    field 11 0 32, field 12 1 32, stateDiff, combine,
    field 11 0 40, field 12 1 40, stateDiff, combine,
    field 11 0 48, field 12 1 48, stateDiff, combine,
    field 11 0 56, field 12 1 56, stateDiff, combine,
    field 11 0 64, field 12 1 64, stateDiff, combine,
    field 11 0 72, field 12 1 72, stateDiff, combine,
    field 11 0 80, field 12 1 80, stateDiff, combine,
    field 11 0 88, field 12 1 88, stateDiff, combine,
    field 11 0 96, field 12 1 96, stateDiff, combine,
    field 11 0 104, field 12 1 104, stateDiff, combine,
    field 11 0 112, field 12 1 112, stateDiff, combine, regOp .SUBS .xzr (r 10) .xzr, .bCond .EQ 24,
    field 10 1 120, regOp .ADD (r 0) (r 0) (r 10), immOp .ADD 9 9 1, .b (-252),
    absent, publish, movZ 0 0, retInst]

theorem decoded (i : Fin 69) : decode (words)[i.val]! = some (instrs)[i.val]! := by decide +revert

def program (e : Env) : Program := .ofWords e.base (words).toList

structure Image (e : Env) : Prop where
  offset : e.entryOffset = 0
  size : e.textBytes = 276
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
    (placed : e.prog.CodeLoaded s.mem) {i : Fin 69} (pc : s.pc = pcAt e i.val) :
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
  have hsize : e.prog.code.length = 276 := by
    rw [h.prog, program, ofWords_code_length]
    decide
  have hbase : e.prog.base = e.base := by rw [h.prog, program]; rfl
  have hout : ¬Within out 8 (e.prog.base + addr i) := fun hw => by
    apply apart _ hw
    rw [hbase, hsize] at hfit
    have hi' : i < 276 := hsize ▸ hi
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

private theorem one {e : Env} {s t : State} {ev : Event} {i : Fin 69}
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
  right : get s 1 = addr a.query
  out : get s 2 = addr a.out
  saved : ∀ k, 18 ≤ k → k ≤ 30 → get s k = get e.state k

def quiet (e : Env) (i : Nat) : Event := ⟨pcAt e i, e.state.sp, [], none⟩


def finishLog (e : Env) (a : Args) : List Event :=
  [⟨pcAt e 66,e.state.sp,[⟨true,addr a.out,8⟩],none⟩, quiet e 67, quiet e 68]

private def Runs (e : Env) (m : Lantern.Reference.Memory) (a : Args) (s : State)
    (n : Nat) (log : List Event) : Prop :=
  ∃ f, DWalk e.prog e.mkEvent 0 s f log ∧ machine.returned e f ∧
    (get f 0).toNat = Status.OK ∧ HoldsU64 f.mem.read8 a.out n ∧
    (∀ p, ¬contract.writable m a p → f.mem.read8 p = m p) ∧
    f.mem = e.state.mem.write64 (addr a.out) (addr n)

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


private theorem finish {e : Env} {m : Lantern.Reference.Memory} {a : Args}
    (he : Entry m a) (ha : admitted e m a) (b : State) (h : Ready e a 66 b)
    (n : Nat) (bound : n < 2^64) (index : get b 9 = addr n) :
    Runs e m a b n (finishLog e a) := by
  let val := addr n
  let c := (b.setMem (e.state.mem.write64 (addr a.out) val)).advancePC
  let d := (put c 0 0).advancePC
  let f := d.setPC (ret e)
  have loaded : e.prog.CodeLoaded b.mem := h.mem.symm ▸ ha.2.loaded
  have loaded' : e.prog.CodeLoaded c.mem :=
    codeAfterStore ha.1 he.outFits val ha.2.dataApart ha.2.loaded
  have pb := h.pc
  have pc : c.pc = pcAt e 67 :=
    advancePcAt (s := b.setMem (e.state.mem.write64 (addr a.out) val)) pb
  have pd : d.pc = pcAt e 68 := advancePcAt (s := put c 0 0) pc
  have out := h.out
  have store : e.prog.evalInst publish b = c := by
    have perm : b.mem.canWrite (get b 2) 8 = true := by
      rw [out,show b.mem = e.state.mem from h.mem]
      exact canWrite8_of_canWrite1 _ _ (fun _ hj => (ha.2.writePerm _
        (addr_within_sub he.outFits (by decide : 0 + 8 ≤ 8) hj)).2)
    rw [storeStep _ _ perm,out,show b.mem = e.state.mem from h.mem,
      index]
  have saved (k : Nat) (lo : 18 ≤ k) (up : k ≤ 30) : get d k = get e.state k := by
    have same : get c k = get b k := rfl
    simp only [d,getNext,getPutOther _ _ _ _ (apartReg lo up (by decide : 0 < 18)),same]
    exact h.saved k lo up
  have last : e.prog.evalInst retInst d = f := by
    rw [retStep,saved 30 (by decide) (by decide)]
    rfl
  have hit := fetch (s := d) (i := ⟨68,by decide⟩) ha.1 loaded' pd
  change _ = some retInst at hit
  have done := DWalk.last (s := d) (prog := e.prog) (mkEv := e.mkEvent) h.running
    hit (by rfl) (by rw [last]; exact h.running)
  have obs : e.mkEvent retInst d = quiet e 68 := by
    rw [ha.1.mkEvent]
    exact Event.mk.injEq .. |>.mpr ⟨pd,h.sp,rfl,rfl⟩
  rw [last,obs] at done

  have second : Fragment e b c ⟨pcAt e 66,e.state.sp,[⟨true,addr a.out,8⟩],none⟩ := by
    apply one (s := b) (i := ⟨66,by decide⟩) ha.1 loaded h.running pb rfl rfl store
    exact Event.mk.injEq .. |>.mpr ⟨pb,h.sp,congrArg (fun p => [DataAccess.mk true p 8])
        ((BitVec.add_zero (get b 2)).trans out),rfl⟩
  have third : Fragment e c d (quiet e 67) :=
    one (s := c) (i := ⟨67,by decide⟩) ha.1 loaded' h.running pc rfl rfl
      (movZStep e.prog c 0 0) (Event.mk.injEq .. |>.mpr ⟨pc,h.sp,rfl,rfl⟩)
  refine ⟨f,second _ _ (third _ _ done),⟨⟨rfl,h.sp,?_,?_⟩,h.fp⟩,?_,?_,?_,rfl⟩
  · intro j lo up
    exact saved j (by omega) (by omega)
  · exact saved 18 (by decide) (by decide)
  · simp only [f,d,getPc,getNext,getPutSame _ 0 _ (by decide)]
    rfl
  · have value : val.toNat = n := Nat.mod_eq_of_lt bound
    rw [← value]
    exact ⟨val.isLt,readLE_write64 e.state.mem a.out val he.outFits⟩
  · intro q hq
    change (e.state.mem.write64 (addr a.out) val).read8 q = _
    rw [read8_write64_outside _ _ he.outFits _ _ hq,ha.2.memory]

private theorem condCC (x y : BitVec 64) :
    ConditionHolds .CC (AddWithCarry64 x (~~~y) true).2 = decide (x < y) := by
  change (!(AddWithCarry64 x (~~~y) true).2.c) = _
  rw [subC]
  apply Bool.eq_iff_iff.mpr
  simp only [Bool.not_eq_true', decide_eq_false_iff_not, decide_eq_true_eq, BitVec.lt_def, Nat.not_le]

private theorem condEQ (x y : BitVec 64) :
    ConditionHolds .EQ (AddWithCarry64 x (~~~y) true).2 = decide (x = y) := by
  simp only [ConditionHolds, subZ]
  apply Bool.eq_iff_iff.mpr
  simp only [beq_iff_eq, decide_eq_true_eq]
  bv_omega



def readLog (e : Env) (i p : Nat) : Event :=
  ⟨pcAt e i,e.state.sp,[⟨false,addr p,8⟩],none⟩

def scan (e : Env) (m : Lantern.Reference.Memory) (a : Args) : Nat → Nat → List Event
  | _, 0 => readLog e 1 (a.query+16) :: quiet e 2 :: quiet e 3 :: quiet e 65 :: finishLog e a
  | i, n+1 =>
    readLog e 1 (a.query+16) :: quiet e 2 :: quiet e 3 ::
    readLog e 4 (atIndex a i) :: readLog e 5 a.query :: quiet e 6 :: readLog e 7 (atIndex a i + 8) :: readLog e 8 (a.query+8) ::
      quiet e 9 :: quiet e 10 :: readLog e 11 (atIndex a i + 24) :: readLog e 12 (a.query+24) ::
      quiet e 13 :: quiet e 14 :: readLog e 15 (atIndex a i + 32) :: readLog e 16 (a.query+32) ::
      quiet e 17 :: quiet e 18 :: readLog e 19 (atIndex a i + 40) :: readLog e 20 (a.query+40) ::
      quiet e 21 :: quiet e 22 :: readLog e 23 (atIndex a i + 48) :: readLog e 24 (a.query+48) ::
      quiet e 25 :: quiet e 26 :: readLog e 27 (atIndex a i + 56) :: readLog e 28 (a.query+56) ::
      quiet e 29 :: quiet e 30 :: readLog e 31 (atIndex a i + 64) :: readLog e 32 (a.query+64) ::
      quiet e 33 :: quiet e 34 :: readLog e 35 (atIndex a i + 72) :: readLog e 36 (a.query+72) ::
      quiet e 37 :: quiet e 38 :: readLog e 39 (atIndex a i + 80) :: readLog e 40 (a.query+80) ::
      quiet e 41 :: quiet e 42 :: readLog e 43 (atIndex a i + 88) :: readLog e 44 (a.query+88) ::
      quiet e 45 :: quiet e 46 :: readLog e 47 (atIndex a i + 96) :: readLog e 48 (a.query+96) ::
      quiet e 49 :: quiet e 50 :: readLog e 51 (atIndex a i + 104) :: readLog e 52 (a.query+104) ::
      quiet e 53 :: quiet e 54 :: readLog e 55 (atIndex a i + 112) :: readLog e 56 (a.query+112) ::
      quiet e 57 :: quiet e 58 :: quiet e 59 :: quiet e 60 ::
      (if hit m a i then finishLog e a else
        readLog e 61 (a.query+120) :: quiet e 62 :: quiet e 63 :: quiet e 64 :: scan e m a (i+1) n)

private theorem readStep {e : Env} {m : Lantern.Reference.Memory} {a : Args}
    (ha : admitted e m a) {s : State} {i : Nat} (h : Ready e a i s)
    (dst base off p : Nat) (small : dst = 10 ∨ dst = 11 ∨ dst = 12)
    (hi : i < 69) (op : instrs[i]! = field dst base (addr off))
    (loc : get s base + addr off = addr p)
    (permit : ∀ j : Nat, j < 8 → Readable a (addr p + addr j)) :
    let b := (put s dst (addr (u64At m p))).advancePC
    Fragment e s b (readLog e i p) ∧ Ready e a (i+1) b ∧
      get b dst = addr (u64At m p) ∧ get b 9 = get s 9 ∧ get b 0 = get s 0 := by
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
  · refine ⟨⟨advancePcAt (s := put s dst _) h.pc,h.running,h.mem,h.sp,h.fp,?_,?_,?_⟩,?_,?_,?_⟩
    · rcases small with rfl|rfl|rfl <;> simp (config := {decide := true}) only [b,getNext,getPutOther,h.right]
    · rcases small with rfl|rfl|rfl <;> simp (config := {decide := true}) only [b,getNext,getPutOther,h.out]
    · intro j lo up
      simp only [b,getNext,getPutOther _ _ _ _ (apartReg lo up (show dst < 18 by omega)),h.saved j lo up]
    all_goals rcases small with rfl|rfl|rfl <;> simp (config := {decide := true}) only [b,getNext,getPutSame,getPutOther]

private theorem logicalStep {e : Env} {m : Lantern.Reference.Memory} {a : Args}
    (ha : admitted e m a) {s : State} {i : Nat} (h : Ready e a i s)
    (dst : Nat) (v : BitVec 64) (small : dst = 10 ∨ dst = 11 ∨ dst = 12)
    (hi : i < 69) (op : Instr) (hw : instrs[i]! = op)
    (heval : e.prog.evalInst op s = (put s dst v).advancePC)
    (hQuiet : event op s = quiet e i) (hx : isReturn op = false) (hy : isCall op = false) :
    let b := (put s dst v).advancePC
    Fragment e s b (quiet e i) ∧ Ready e a (i+1) b ∧
      get b dst = v ∧ get b 9 = get s 9 ∧ get b 0 = get s 0 := by
  intro b
  constructor
  · apply one (i := ⟨i,hi⟩) ha.1 (h.mem.symm ▸ ha.2.loaded) h.running h.pc
    all_goals simp only [hw]
    · exact hx
    · exact hy
    · exact heval
    · exact hQuiet
  · refine ⟨⟨advancePcAt (s := put s dst _) h.pc,h.running,h.mem,h.sp,h.fp,?_,?_,?_⟩,?_,?_,?_⟩
    · rcases small with rfl|rfl|rfl <;> simp (config := {decide := true}) only [b,getNext,getPutOther,h.right]
    · rcases small with rfl|rfl|rfl <;> simp (config := {decide := true}) only [b,getNext,getPutOther,h.out]
    · intro j lo up
      simp only [b,getNext,getPutOther _ _ _ _ (apartReg lo up (show dst < 18 by omega)),h.saved j lo up]
    all_goals rcases small with rfl|rfl|rfl <;> simp (config := {decide := true}) only [b,getNext,getPutSame,getPutOther]

private theorem miss {e : Env} {m : Lantern.Reference.Memory} {a : Args}
    (he : Entry m a) (ha : admitted e m a) (s : State) (h : Ready e a 65 s) :
    Runs e m a s missing (quiet e 65 :: finishLog e a) := by
  let b := (put s 9 (addr missing)).advancePC
  have op : e.prog.evalInst absent s = b := by rfl
  have first : Fragment e s b (quiet e 65) :=
    one (i := ⟨65,by decide⟩) ha.1 (h.mem.symm ▸ ha.2.loaded) h.running h.pc rfl rfl op
      (Event.mk.injEq .. |>.mpr ⟨h.pc,h.sp,rfl,rfl⟩)
  have B : Ready e a 66 b := by
    refine ⟨advancePcAt (s := put s 9 _) h.pc,h.running,h.mem,h.sp,h.fp,?_,?_,?_⟩
    · simp (config := {decide := true}) only [b,getNext,getPutOther,h.right]
    · simp (config := {decide := true}) only [b,getNext,getPutOther,h.out]
    · intro j lo up
      simp only [b,getNext,getPutOther _ _ _ _ (apartReg lo up (by decide : 9 < 18)),h.saved j lo up]
  obtain ⟨f,walk,post⟩ := finish he ha b B missing (by decide)
    (by simp only [b,getNext,getPutSame _ 9 _ (by decide)])
  exact ⟨f,first _ _ walk,post⟩

private theorem advance {e : Env} {m : Lantern.Reference.Memory} {a : Args}
    (he : Entry m a) (ha : admitted e m a) (i n : Nat)
    (next : ∀ t, Ready e a 1 t → get t 9 = addr (i+1) → get t 0 = addr (atIndex a (i+1)) →
      Runs e m a t (search m a (i+1) n) (scan e m a (i+1) n))
    (s : State) (h : Ready e a 61 s) (ix : get s 9 = addr i) (row : get s 0 = addr (atIndex a i)) :
    Runs e m a s (search m a (i+1) n)
      (readLog e 61 (a.query+120) :: quiet e 62 :: quiet e 63 :: quiet e 64 :: scan e m a (i+1) n) := by
  let b := (put s 10 (addr (u64At m (a.query+120)))).advancePC
  obtain ⟨first,B,v,ixB,rowB⟩ := readStep ha h 10 1 120 (a.query+120) (by decide) (by decide) rfl
    (by rw [h.right,← BitVec.ofNat_add]) (fun _ hj => Or.inr (addr_within_sub he.queryFit (by decide : 120+8 ≤ 128) hj))
  let c := (put b 0 (addr (atIndex a (i+1)))).advancePC
  let d := (put c 9 (addr (i+1))).advancePC
  let t := d.setPC (d.pc + (-252))
  have add : e.prog.evalInst (regOp .ADD (r 0) (r 0) (r 10)) b = c := by
    change get b 0 = _ at rowB
    change get b 10 = _ at v
    rw [addRegStep,rowB,row,v,he.strideEq,← BitVec.ofNat_add,nextIndex]
  have inc : e.prog.evalInst (immOp .ADD 9 9 1) c = d := by
    have x : get c 9 = addr i := by
      simp only [c,getNext,getPutOther _ _ _ _ (by decide : 9#5 ≠ 0#5)]
      exact ixB.trans ix
    rw [bump,x,show addr i + 1 = addr (i+1) from (BitVec.ofNat_add ..).symm]
  have pc : c.pc = pcAt e 63 := advancePcAt (s := put b 0 _) B.pc
  have pd : d.pc = pcAt e 64 := advancePcAt (s := put c 9 _) pc
  have loaded : e.prog.CodeLoaded s.mem := h.mem.symm ▸ ha.2.loaded
  have second : Fragment e b c (quiet e 62) :=
    one (s := b) (i := ⟨62,by decide⟩) ha.1 loaded h.running B.pc rfl rfl add
      (Event.mk.injEq .. |>.mpr ⟨B.pc,h.sp,rfl,rfl⟩)
  have third : Fragment e c d (quiet e 63) :=
    one (s := c) (i := ⟨63,by decide⟩) ha.1 loaded h.running pc rfl rfl inc
      (Event.mk.injEq .. |>.mpr ⟨pc,h.sp,rfl,rfl⟩)
  have fourth : Fragment e d t (quiet e 64) :=
    one (s := d) (t := t) (i := ⟨64,by decide⟩) ha.1 loaded h.running pd rfl rfl rfl
      (Event.mk.injEq .. |>.mpr ⟨pd,h.sp,rfl,rfl⟩)
  have T : Ready e a 1 t := by
    refine ⟨pcForward pd (-252) (by decide),h.running,h.mem,h.sp,h.fp,?_,?_,?_⟩
    · simp (config := {decide := true}) only [t,d,c,b,getPc,getNext,getPutOther,h.right]
    · simp (config := {decide := true}) only [t,d,c,b,getPc,getNext,getPutOther,h.out]
    · intro j lo up
      simp only [t,d,c,b,getPc,getNext,getPutOther _ _ _ _ (apartReg lo up (by decide : 0 < 18)),
        getPutOther _ _ _ _ (apartReg lo up (by decide : 9 < 18)),
        getPutOther _ _ _ _ (apartReg lo up (by decide : 10 < 18)),h.saved j lo up]
  obtain ⟨f,walk,post⟩ := next t T
    (by simp (config := {decide := true}) only [t,d,getPc,getNext,getPutSame])
    (by simp (config := {decide := true}) only [t,d,c,getPc,getNext,getPutSame,getPutOther])
  exact ⟨f,first _ _ (second _ _ (third _ _ (fourth _ _ walk))),post⟩


private theorem finishInspection {e : Env} {m : Lantern.Reference.Memory} {a : Args}
    (he : Entry m a) (ha : admitted e m a) (i n : Nat) (lt : i < a.count)
    (next : ∀ t, Ready e a 1 t → get t 9 = addr (i+1) → get t 0 = addr (atIndex a (i+1)) →
      Runs e m a t (search m a (i+1) n) (scan e m a (i+1) n))
    (v₃ : State) (h : Ready e a 59 v₃) (ix : get v₃ 9 = addr i)
    (row : get v₃ 0 = addr (atIndex a i)) (valV₃ : get v₃ 10 = mismatch m a i) :
    Runs e m a v₃ (search m a i (n+1))
      (quiet e 59 :: quiet e 60 ::
        (if hit m a i then finishLog e a else
          readLog e 61 (a.query+120) :: quiet e 62 :: quiet e 63 :: quiet e 64 :: scan e m a (i+1) n)) := by
  let t := (v₃.setPState (AddWithCarry64 (mismatch m a i) (~~~0) true).2).advancePC
  have cmp : e.prog.evalInst (regOp .SUBS .xzr (r 10) .xzr) v₃ = t := by
    have eq (s : State) : e.prog.evalInst (regOp .SUBS .xzr (r 10) .xzr) s =
        (s.setPState (AddWithCarry64 (get s 10) (~~~0) true).2).advancePC := by rfl
    rw [eq]
    change get v₃ 10 = _ at valV₃
    rw [valV₃]
  have pt : t.pc = pcAt e 60 := advancePcAt (s := v₃.setPState _) h.pc
  have loaded : e.prog.CodeLoaded v₃.mem := h.mem.symm ▸ ha.2.loaded
  have third : Fragment e v₃ t (quiet e 59) :=
    one (s := v₃) (i := ⟨59,by decide⟩) ha.1 loaded h.running h.pc rfl rfl cmp
      (Event.mk.injEq .. |>.mpr ⟨h.pc,h.sp,rfl,rfl⟩)
  have fourth : Fragment e t (e.prog.evalInst (.bCond .EQ 24) t) (quiet e 60) :=
    one (s := t) (i := ⟨60,by decide⟩) ha.1 loaded h.running pt rfl rfl rfl
      (Event.mk.injEq .. |>.mpr ⟨pt,h.sp,rfl,rfl⟩)
  have branch : e.prog.evalInst (.bCond .EQ 24) t =
      if hit m a i then t.setPC (t.pc+24) else t.advancePC := by
    change (if ConditionHolds .EQ (AddWithCarry64 (mismatch m a i) (~~~0#64) true).2 then _ else _) = _
    simp only [condEQ,decide_eq_true_eq,show (0 : BitVec 64) = 0#64 from rfl,hit_iff]
  rw [branch] at fourth
  rw [more]
  have index : get t 9 = addr i := ix
  by_cases same : hit m a i
  · rw [ite_eq_left same] at fourth
    rw [ite_eq_left same,ite_eq_left same]
    have T : Ready e a 66 (t.setPC (t.pc+24)) :=
      ⟨pcForward pt 24 (by decide),h.running,h.mem,h.sp,h.fp,h.right,h.out,h.saved⟩
    obtain ⟨f,walk,post⟩ := finish he ha _ T i (Nat.lt_trans lt (countBound he)) index
    exact ⟨f,third _ _ (fourth _ _ walk),post⟩
  · rw [ite_eq_right same] at fourth
    rw [ite_eq_right same,ite_eq_right same]
    have T : Ready e a 61 t.advancePC :=
      ⟨advancePcAt pt,h.running,h.mem,h.sp,h.fp,h.right,h.out,h.saved⟩
    obtain ⟨f,walk,post⟩ := advance he ha i n next _ T index row
    exact ⟨f,third _ _ (fourth _ _ walk),post⟩

private theorem compare112 {e : Env} {m : Lantern.Reference.Memory} {a : Args}
    (he : Entry m a) (ha : admitted e m a) (i n : Nat) (lt : i < a.count)
    (next : ∀ t, Ready e a 1 t → get t 9 = addr (i+1) → get t 0 = addr (atIndex a (i+1)) →
      Runs e m a t (search m a (i+1) n) (scan e m a (i+1) n))
    (s : State) (h : Ready e a 55 s) (ix : get s 9 = addr i)
    (row : get s 0 = addr (atIndex a i)) (tag : get s 10 =
      (addr (u64At m (atIndex a i+0)) ^^^ addr (u64At m (a.query+0))) |||
      (addr (u64At m (atIndex a i+8)) ^^^ addr (u64At m (a.query+8))) |||
      (addr (u64At m (atIndex a i+24)) ^^^ addr (u64At m (a.query+24))) |||
      (addr (u64At m (atIndex a i+32)) ^^^ addr (u64At m (a.query+32))) |||
      (addr (u64At m (atIndex a i+40)) ^^^ addr (u64At m (a.query+40))) |||
      (addr (u64At m (atIndex a i+48)) ^^^ addr (u64At m (a.query+48))) |||
      (addr (u64At m (atIndex a i+56)) ^^^ addr (u64At m (a.query+56))) |||
      (addr (u64At m (atIndex a i+64)) ^^^ addr (u64At m (a.query+64))) |||
      (addr (u64At m (atIndex a i+72)) ^^^ addr (u64At m (a.query+72))) |||
      (addr (u64At m (atIndex a i+80)) ^^^ addr (u64At m (a.query+80))) |||
      (addr (u64At m (atIndex a i+88)) ^^^ addr (u64At m (a.query+88))) |||
      (addr (u64At m (atIndex a i+96)) ^^^ addr (u64At m (a.query+96))) |||
      (addr (u64At m (atIndex a i+104)) ^^^ addr (u64At m (a.query+104)))) :
    Runs e m a s (search m a i (n+1))
      (readLog e 55 (atIndex a i + 112) :: readLog e 56 (a.query+112) ::
      quiet e 57 :: quiet e 58 :: quiet e 59 :: quiet e 60 ::
        (if hit m a i then finishLog e a else
          readLog e 61 (a.query+120) :: quiet e 62 :: quiet e 63 :: quiet e 64 :: scan e m a (i+1) n)) := by
  let x := addr (u64At m (atIndex a i+112))
  let y := addr (u64At m (a.query+112))
  let b := (put s 11 x).advancePC
  let c := (put b 12 y).advancePC
  let u := (put c 11 (x ^^^ y)).advancePC
  let v := (put u 10 (get s 10 ||| (x ^^^ y))).advancePC
  obtain ⟨first,B,_,ixB,rowB⟩ := readStep ha h 11 0 112 (atIndex a i+112) (by decide) (by decide) rfl
    (by rw [row,← BitVec.ofNat_add]) (by
      intro j hj
      apply Or.inl
      rw [show atIndex a i + 112 = a.table + (i*a.stride+112) from Nat.add_assoc ..]
      exact addr_within_sub he.tableFit (by have := fitAt he lt;omega : i*a.stride+112+8 ≤ a.count*a.stride) hj)
  obtain ⟨second,C,_,ixC,rowC⟩ := readStep ha (s:=b) B 12 1 112 (a.query+112) (by decide) (by decide) rfl
    (by rw [B.right,← BitVec.ofNat_add]) (fun _ hj => Or.inr (addr_within_sub he.queryFit (by decide : 112+8 ≤ 128) hj))
  have evalu : e.prog.evalInst stateDiff c = u := by
    have eq (s : State) : e.prog.evalInst stateDiff s =
        (put s 11 (get s 11 ^^^ get s 12)).advancePC := by
      simp [Program.evalInst,execInstWithSvc,shiftVal,shift64,evalLogical,State.readReg,State.writeReg]
    rw [eq]
    simp (config := {decide := true}) only [b,c,u,v,getNext,getPutOther,getPutSame]
    <;> rfl
  obtain ⟨stepu,U,valu,ixu,rowu⟩ := logicalStep ha (s := c) C 11 (x ^^^ y)
    (by decide) (by decide) stateDiff rfl evalu (Event.mk.injEq .. |>.mpr ⟨C.pc,h.sp,rfl,rfl⟩) rfl rfl
  have evalv : e.prog.evalInst combine u = v := by
    have eq (s : State) : e.prog.evalInst combine s =
        (put s 10 (get s 10 ||| get s 11)).advancePC := by
      simp [Program.evalInst,execInstWithSvc,shiftVal,shift64,evalLogical,State.readReg,State.writeReg]
    rw [eq]
    simp (config := {decide := true}) only [b,c,u,v,getNext,getPutOther,getPutSame]
    <;> rfl
  obtain ⟨stepv,V,valv,ixv,rowv⟩ := logicalStep ha (s := u) U 10 (get s 10 ||| (x ^^^ y))
    (by decide) (by decide) combine rfl evalv (Event.mk.injEq .. |>.mpr ⟨U.pc,h.sp,rfl,rfl⟩) rfl rfl
  change get v 10 = get s 10 ||| (x ^^^ y) at valv
  rw [tag] at valv
  obtain ⟨f,walk,post⟩ := finishInspection he ha i n lt next v V
    (ixv.trans (ixu.trans (ixC.trans (ixB.trans ix)))) (rowv.trans (rowu.trans (rowC.trans (rowB.trans row)))) valv
  exact ⟨f,first _ _ (second _ _ (stepu _ _ (stepv _ _ walk))),post⟩

private theorem compare104 {e : Env} {m : Lantern.Reference.Memory} {a : Args}
    (he : Entry m a) (ha : admitted e m a) (i n : Nat) (lt : i < a.count)
    (next : ∀ t, Ready e a 1 t → get t 9 = addr (i+1) → get t 0 = addr (atIndex a (i+1)) →
      Runs e m a t (search m a (i+1) n) (scan e m a (i+1) n))
    (s : State) (h : Ready e a 51 s) (ix : get s 9 = addr i)
    (row : get s 0 = addr (atIndex a i)) (tag : get s 10 =
      (addr (u64At m (atIndex a i+0)) ^^^ addr (u64At m (a.query+0))) |||
      (addr (u64At m (atIndex a i+8)) ^^^ addr (u64At m (a.query+8))) |||
      (addr (u64At m (atIndex a i+24)) ^^^ addr (u64At m (a.query+24))) |||
      (addr (u64At m (atIndex a i+32)) ^^^ addr (u64At m (a.query+32))) |||
      (addr (u64At m (atIndex a i+40)) ^^^ addr (u64At m (a.query+40))) |||
      (addr (u64At m (atIndex a i+48)) ^^^ addr (u64At m (a.query+48))) |||
      (addr (u64At m (atIndex a i+56)) ^^^ addr (u64At m (a.query+56))) |||
      (addr (u64At m (atIndex a i+64)) ^^^ addr (u64At m (a.query+64))) |||
      (addr (u64At m (atIndex a i+72)) ^^^ addr (u64At m (a.query+72))) |||
      (addr (u64At m (atIndex a i+80)) ^^^ addr (u64At m (a.query+80))) |||
      (addr (u64At m (atIndex a i+88)) ^^^ addr (u64At m (a.query+88))) |||
      (addr (u64At m (atIndex a i+96)) ^^^ addr (u64At m (a.query+96)))) :
    Runs e m a s (search m a i (n+1))
      (readLog e 51 (atIndex a i + 104) :: readLog e 52 (a.query+104) ::
      quiet e 53 :: quiet e 54 :: readLog e 55 (atIndex a i + 112) :: readLog e 56 (a.query+112) ::
      quiet e 57 :: quiet e 58 :: quiet e 59 :: quiet e 60 ::
        (if hit m a i then finishLog e a else
          readLog e 61 (a.query+120) :: quiet e 62 :: quiet e 63 :: quiet e 64 :: scan e m a (i+1) n)) := by
  let x := addr (u64At m (atIndex a i+104))
  let y := addr (u64At m (a.query+104))
  let b := (put s 11 x).advancePC
  let c := (put b 12 y).advancePC
  let u := (put c 11 (x ^^^ y)).advancePC
  let v := (put u 10 (get s 10 ||| (x ^^^ y))).advancePC
  obtain ⟨first,B,_,ixB,rowB⟩ := readStep ha h 11 0 104 (atIndex a i+104) (by decide) (by decide) rfl
    (by rw [row,← BitVec.ofNat_add]) (by
      intro j hj
      apply Or.inl
      rw [show atIndex a i + 104 = a.table + (i*a.stride+104) from Nat.add_assoc ..]
      exact addr_within_sub he.tableFit (by have := fitAt he lt;omega : i*a.stride+104+8 ≤ a.count*a.stride) hj)
  obtain ⟨second,C,_,ixC,rowC⟩ := readStep ha (s:=b) B 12 1 104 (a.query+104) (by decide) (by decide) rfl
    (by rw [B.right,← BitVec.ofNat_add]) (fun _ hj => Or.inr (addr_within_sub he.queryFit (by decide : 104+8 ≤ 128) hj))
  have evalu : e.prog.evalInst stateDiff c = u := by
    have eq (s : State) : e.prog.evalInst stateDiff s =
        (put s 11 (get s 11 ^^^ get s 12)).advancePC := by
      simp [Program.evalInst,execInstWithSvc,shiftVal,shift64,evalLogical,State.readReg,State.writeReg]
    rw [eq]
    simp (config := {decide := true}) only [b,c,u,v,getNext,getPutOther,getPutSame]
    <;> rfl
  obtain ⟨stepu,U,valu,ixu,rowu⟩ := logicalStep ha (s := c) C 11 (x ^^^ y)
    (by decide) (by decide) stateDiff rfl evalu (Event.mk.injEq .. |>.mpr ⟨C.pc,h.sp,rfl,rfl⟩) rfl rfl
  have evalv : e.prog.evalInst combine u = v := by
    have eq (s : State) : e.prog.evalInst combine s =
        (put s 10 (get s 10 ||| get s 11)).advancePC := by
      simp [Program.evalInst,execInstWithSvc,shiftVal,shift64,evalLogical,State.readReg,State.writeReg]
    rw [eq]
    simp (config := {decide := true}) only [b,c,u,v,getNext,getPutOther,getPutSame]
    <;> rfl
  obtain ⟨stepv,V,valv,ixv,rowv⟩ := logicalStep ha (s := u) U 10 (get s 10 ||| (x ^^^ y))
    (by decide) (by decide) combine rfl evalv (Event.mk.injEq .. |>.mpr ⟨U.pc,h.sp,rfl,rfl⟩) rfl rfl
  change get v 10 = get s 10 ||| (x ^^^ y) at valv
  rw [tag] at valv
  obtain ⟨f,walk,post⟩ := compare112 he ha i n lt next v V
    (ixv.trans (ixu.trans (ixC.trans (ixB.trans ix)))) (rowv.trans (rowu.trans (rowC.trans (rowB.trans row)))) valv
  exact ⟨f,first _ _ (second _ _ (stepu _ _ (stepv _ _ walk))),post⟩

private theorem compare96 {e : Env} {m : Lantern.Reference.Memory} {a : Args}
    (he : Entry m a) (ha : admitted e m a) (i n : Nat) (lt : i < a.count)
    (next : ∀ t, Ready e a 1 t → get t 9 = addr (i+1) → get t 0 = addr (atIndex a (i+1)) →
      Runs e m a t (search m a (i+1) n) (scan e m a (i+1) n))
    (s : State) (h : Ready e a 47 s) (ix : get s 9 = addr i)
    (row : get s 0 = addr (atIndex a i)) (tag : get s 10 =
      (addr (u64At m (atIndex a i+0)) ^^^ addr (u64At m (a.query+0))) |||
      (addr (u64At m (atIndex a i+8)) ^^^ addr (u64At m (a.query+8))) |||
      (addr (u64At m (atIndex a i+24)) ^^^ addr (u64At m (a.query+24))) |||
      (addr (u64At m (atIndex a i+32)) ^^^ addr (u64At m (a.query+32))) |||
      (addr (u64At m (atIndex a i+40)) ^^^ addr (u64At m (a.query+40))) |||
      (addr (u64At m (atIndex a i+48)) ^^^ addr (u64At m (a.query+48))) |||
      (addr (u64At m (atIndex a i+56)) ^^^ addr (u64At m (a.query+56))) |||
      (addr (u64At m (atIndex a i+64)) ^^^ addr (u64At m (a.query+64))) |||
      (addr (u64At m (atIndex a i+72)) ^^^ addr (u64At m (a.query+72))) |||
      (addr (u64At m (atIndex a i+80)) ^^^ addr (u64At m (a.query+80))) |||
      (addr (u64At m (atIndex a i+88)) ^^^ addr (u64At m (a.query+88)))) :
    Runs e m a s (search m a i (n+1))
      (readLog e 47 (atIndex a i + 96) :: readLog e 48 (a.query+96) ::
      quiet e 49 :: quiet e 50 :: readLog e 51 (atIndex a i + 104) :: readLog e 52 (a.query+104) ::
      quiet e 53 :: quiet e 54 :: readLog e 55 (atIndex a i + 112) :: readLog e 56 (a.query+112) ::
      quiet e 57 :: quiet e 58 :: quiet e 59 :: quiet e 60 ::
        (if hit m a i then finishLog e a else
          readLog e 61 (a.query+120) :: quiet e 62 :: quiet e 63 :: quiet e 64 :: scan e m a (i+1) n)) := by
  let x := addr (u64At m (atIndex a i+96))
  let y := addr (u64At m (a.query+96))
  let b := (put s 11 x).advancePC
  let c := (put b 12 y).advancePC
  let u := (put c 11 (x ^^^ y)).advancePC
  let v := (put u 10 (get s 10 ||| (x ^^^ y))).advancePC
  obtain ⟨first,B,_,ixB,rowB⟩ := readStep ha h 11 0 96 (atIndex a i+96) (by decide) (by decide) rfl
    (by rw [row,← BitVec.ofNat_add]) (by
      intro j hj
      apply Or.inl
      rw [show atIndex a i + 96 = a.table + (i*a.stride+96) from Nat.add_assoc ..]
      exact addr_within_sub he.tableFit (by have := fitAt he lt;omega : i*a.stride+96+8 ≤ a.count*a.stride) hj)
  obtain ⟨second,C,_,ixC,rowC⟩ := readStep ha (s:=b) B 12 1 96 (a.query+96) (by decide) (by decide) rfl
    (by rw [B.right,← BitVec.ofNat_add]) (fun _ hj => Or.inr (addr_within_sub he.queryFit (by decide : 96+8 ≤ 128) hj))
  have evalu : e.prog.evalInst stateDiff c = u := by
    have eq (s : State) : e.prog.evalInst stateDiff s =
        (put s 11 (get s 11 ^^^ get s 12)).advancePC := by
      simp [Program.evalInst,execInstWithSvc,shiftVal,shift64,evalLogical,State.readReg,State.writeReg]
    rw [eq]
    simp (config := {decide := true}) only [b,c,u,v,getNext,getPutOther,getPutSame]
    <;> rfl
  obtain ⟨stepu,U,valu,ixu,rowu⟩ := logicalStep ha (s := c) C 11 (x ^^^ y)
    (by decide) (by decide) stateDiff rfl evalu (Event.mk.injEq .. |>.mpr ⟨C.pc,h.sp,rfl,rfl⟩) rfl rfl
  have evalv : e.prog.evalInst combine u = v := by
    have eq (s : State) : e.prog.evalInst combine s =
        (put s 10 (get s 10 ||| get s 11)).advancePC := by
      simp [Program.evalInst,execInstWithSvc,shiftVal,shift64,evalLogical,State.readReg,State.writeReg]
    rw [eq]
    simp (config := {decide := true}) only [b,c,u,v,getNext,getPutOther,getPutSame]
    <;> rfl
  obtain ⟨stepv,V,valv,ixv,rowv⟩ := logicalStep ha (s := u) U 10 (get s 10 ||| (x ^^^ y))
    (by decide) (by decide) combine rfl evalv (Event.mk.injEq .. |>.mpr ⟨U.pc,h.sp,rfl,rfl⟩) rfl rfl
  change get v 10 = get s 10 ||| (x ^^^ y) at valv
  rw [tag] at valv
  obtain ⟨f,walk,post⟩ := compare104 he ha i n lt next v V
    (ixv.trans (ixu.trans (ixC.trans (ixB.trans ix)))) (rowv.trans (rowu.trans (rowC.trans (rowB.trans row)))) valv
  exact ⟨f,first _ _ (second _ _ (stepu _ _ (stepv _ _ walk))),post⟩

private theorem compare88 {e : Env} {m : Lantern.Reference.Memory} {a : Args}
    (he : Entry m a) (ha : admitted e m a) (i n : Nat) (lt : i < a.count)
    (next : ∀ t, Ready e a 1 t → get t 9 = addr (i+1) → get t 0 = addr (atIndex a (i+1)) →
      Runs e m a t (search m a (i+1) n) (scan e m a (i+1) n))
    (s : State) (h : Ready e a 43 s) (ix : get s 9 = addr i)
    (row : get s 0 = addr (atIndex a i)) (tag : get s 10 =
      (addr (u64At m (atIndex a i+0)) ^^^ addr (u64At m (a.query+0))) |||
      (addr (u64At m (atIndex a i+8)) ^^^ addr (u64At m (a.query+8))) |||
      (addr (u64At m (atIndex a i+24)) ^^^ addr (u64At m (a.query+24))) |||
      (addr (u64At m (atIndex a i+32)) ^^^ addr (u64At m (a.query+32))) |||
      (addr (u64At m (atIndex a i+40)) ^^^ addr (u64At m (a.query+40))) |||
      (addr (u64At m (atIndex a i+48)) ^^^ addr (u64At m (a.query+48))) |||
      (addr (u64At m (atIndex a i+56)) ^^^ addr (u64At m (a.query+56))) |||
      (addr (u64At m (atIndex a i+64)) ^^^ addr (u64At m (a.query+64))) |||
      (addr (u64At m (atIndex a i+72)) ^^^ addr (u64At m (a.query+72))) |||
      (addr (u64At m (atIndex a i+80)) ^^^ addr (u64At m (a.query+80)))) :
    Runs e m a s (search m a i (n+1))
      (readLog e 43 (atIndex a i + 88) :: readLog e 44 (a.query+88) ::
      quiet e 45 :: quiet e 46 :: readLog e 47 (atIndex a i + 96) :: readLog e 48 (a.query+96) ::
      quiet e 49 :: quiet e 50 :: readLog e 51 (atIndex a i + 104) :: readLog e 52 (a.query+104) ::
      quiet e 53 :: quiet e 54 :: readLog e 55 (atIndex a i + 112) :: readLog e 56 (a.query+112) ::
      quiet e 57 :: quiet e 58 :: quiet e 59 :: quiet e 60 ::
        (if hit m a i then finishLog e a else
          readLog e 61 (a.query+120) :: quiet e 62 :: quiet e 63 :: quiet e 64 :: scan e m a (i+1) n)) := by
  let x := addr (u64At m (atIndex a i+88))
  let y := addr (u64At m (a.query+88))
  let b := (put s 11 x).advancePC
  let c := (put b 12 y).advancePC
  let u := (put c 11 (x ^^^ y)).advancePC
  let v := (put u 10 (get s 10 ||| (x ^^^ y))).advancePC
  obtain ⟨first,B,_,ixB,rowB⟩ := readStep ha h 11 0 88 (atIndex a i+88) (by decide) (by decide) rfl
    (by rw [row,← BitVec.ofNat_add]) (by
      intro j hj
      apply Or.inl
      rw [show atIndex a i + 88 = a.table + (i*a.stride+88) from Nat.add_assoc ..]
      exact addr_within_sub he.tableFit (by have := fitAt he lt;omega : i*a.stride+88+8 ≤ a.count*a.stride) hj)
  obtain ⟨second,C,_,ixC,rowC⟩ := readStep ha (s:=b) B 12 1 88 (a.query+88) (by decide) (by decide) rfl
    (by rw [B.right,← BitVec.ofNat_add]) (fun _ hj => Or.inr (addr_within_sub he.queryFit (by decide : 88+8 ≤ 128) hj))
  have evalu : e.prog.evalInst stateDiff c = u := by
    have eq (s : State) : e.prog.evalInst stateDiff s =
        (put s 11 (get s 11 ^^^ get s 12)).advancePC := by
      simp [Program.evalInst,execInstWithSvc,shiftVal,shift64,evalLogical,State.readReg,State.writeReg]
    rw [eq]
    simp (config := {decide := true}) only [b,c,u,v,getNext,getPutOther,getPutSame]
    <;> rfl
  obtain ⟨stepu,U,valu,ixu,rowu⟩ := logicalStep ha (s := c) C 11 (x ^^^ y)
    (by decide) (by decide) stateDiff rfl evalu (Event.mk.injEq .. |>.mpr ⟨C.pc,h.sp,rfl,rfl⟩) rfl rfl
  have evalv : e.prog.evalInst combine u = v := by
    have eq (s : State) : e.prog.evalInst combine s =
        (put s 10 (get s 10 ||| get s 11)).advancePC := by
      simp [Program.evalInst,execInstWithSvc,shiftVal,shift64,evalLogical,State.readReg,State.writeReg]
    rw [eq]
    simp (config := {decide := true}) only [b,c,u,v,getNext,getPutOther,getPutSame]
    <;> rfl
  obtain ⟨stepv,V,valv,ixv,rowv⟩ := logicalStep ha (s := u) U 10 (get s 10 ||| (x ^^^ y))
    (by decide) (by decide) combine rfl evalv (Event.mk.injEq .. |>.mpr ⟨U.pc,h.sp,rfl,rfl⟩) rfl rfl
  change get v 10 = get s 10 ||| (x ^^^ y) at valv
  rw [tag] at valv
  obtain ⟨f,walk,post⟩ := compare96 he ha i n lt next v V
    (ixv.trans (ixu.trans (ixC.trans (ixB.trans ix)))) (rowv.trans (rowu.trans (rowC.trans (rowB.trans row)))) valv
  exact ⟨f,first _ _ (second _ _ (stepu _ _ (stepv _ _ walk))),post⟩

private theorem compare80 {e : Env} {m : Lantern.Reference.Memory} {a : Args}
    (he : Entry m a) (ha : admitted e m a) (i n : Nat) (lt : i < a.count)
    (next : ∀ t, Ready e a 1 t → get t 9 = addr (i+1) → get t 0 = addr (atIndex a (i+1)) →
      Runs e m a t (search m a (i+1) n) (scan e m a (i+1) n))
    (s : State) (h : Ready e a 39 s) (ix : get s 9 = addr i)
    (row : get s 0 = addr (atIndex a i)) (tag : get s 10 =
      (addr (u64At m (atIndex a i+0)) ^^^ addr (u64At m (a.query+0))) |||
      (addr (u64At m (atIndex a i+8)) ^^^ addr (u64At m (a.query+8))) |||
      (addr (u64At m (atIndex a i+24)) ^^^ addr (u64At m (a.query+24))) |||
      (addr (u64At m (atIndex a i+32)) ^^^ addr (u64At m (a.query+32))) |||
      (addr (u64At m (atIndex a i+40)) ^^^ addr (u64At m (a.query+40))) |||
      (addr (u64At m (atIndex a i+48)) ^^^ addr (u64At m (a.query+48))) |||
      (addr (u64At m (atIndex a i+56)) ^^^ addr (u64At m (a.query+56))) |||
      (addr (u64At m (atIndex a i+64)) ^^^ addr (u64At m (a.query+64))) |||
      (addr (u64At m (atIndex a i+72)) ^^^ addr (u64At m (a.query+72)))) :
    Runs e m a s (search m a i (n+1))
      (readLog e 39 (atIndex a i + 80) :: readLog e 40 (a.query+80) ::
      quiet e 41 :: quiet e 42 :: readLog e 43 (atIndex a i + 88) :: readLog e 44 (a.query+88) ::
      quiet e 45 :: quiet e 46 :: readLog e 47 (atIndex a i + 96) :: readLog e 48 (a.query+96) ::
      quiet e 49 :: quiet e 50 :: readLog e 51 (atIndex a i + 104) :: readLog e 52 (a.query+104) ::
      quiet e 53 :: quiet e 54 :: readLog e 55 (atIndex a i + 112) :: readLog e 56 (a.query+112) ::
      quiet e 57 :: quiet e 58 :: quiet e 59 :: quiet e 60 ::
        (if hit m a i then finishLog e a else
          readLog e 61 (a.query+120) :: quiet e 62 :: quiet e 63 :: quiet e 64 :: scan e m a (i+1) n)) := by
  let x := addr (u64At m (atIndex a i+80))
  let y := addr (u64At m (a.query+80))
  let b := (put s 11 x).advancePC
  let c := (put b 12 y).advancePC
  let u := (put c 11 (x ^^^ y)).advancePC
  let v := (put u 10 (get s 10 ||| (x ^^^ y))).advancePC
  obtain ⟨first,B,_,ixB,rowB⟩ := readStep ha h 11 0 80 (atIndex a i+80) (by decide) (by decide) rfl
    (by rw [row,← BitVec.ofNat_add]) (by
      intro j hj
      apply Or.inl
      rw [show atIndex a i + 80 = a.table + (i*a.stride+80) from Nat.add_assoc ..]
      exact addr_within_sub he.tableFit (by have := fitAt he lt;omega : i*a.stride+80+8 ≤ a.count*a.stride) hj)
  obtain ⟨second,C,_,ixC,rowC⟩ := readStep ha (s:=b) B 12 1 80 (a.query+80) (by decide) (by decide) rfl
    (by rw [B.right,← BitVec.ofNat_add]) (fun _ hj => Or.inr (addr_within_sub he.queryFit (by decide : 80+8 ≤ 128) hj))
  have evalu : e.prog.evalInst stateDiff c = u := by
    have eq (s : State) : e.prog.evalInst stateDiff s =
        (put s 11 (get s 11 ^^^ get s 12)).advancePC := by
      simp [Program.evalInst,execInstWithSvc,shiftVal,shift64,evalLogical,State.readReg,State.writeReg]
    rw [eq]
    simp (config := {decide := true}) only [b,c,u,v,getNext,getPutOther,getPutSame]
    <;> rfl
  obtain ⟨stepu,U,valu,ixu,rowu⟩ := logicalStep ha (s := c) C 11 (x ^^^ y)
    (by decide) (by decide) stateDiff rfl evalu (Event.mk.injEq .. |>.mpr ⟨C.pc,h.sp,rfl,rfl⟩) rfl rfl
  have evalv : e.prog.evalInst combine u = v := by
    have eq (s : State) : e.prog.evalInst combine s =
        (put s 10 (get s 10 ||| get s 11)).advancePC := by
      simp [Program.evalInst,execInstWithSvc,shiftVal,shift64,evalLogical,State.readReg,State.writeReg]
    rw [eq]
    simp (config := {decide := true}) only [b,c,u,v,getNext,getPutOther,getPutSame]
    <;> rfl
  obtain ⟨stepv,V,valv,ixv,rowv⟩ := logicalStep ha (s := u) U 10 (get s 10 ||| (x ^^^ y))
    (by decide) (by decide) combine rfl evalv (Event.mk.injEq .. |>.mpr ⟨U.pc,h.sp,rfl,rfl⟩) rfl rfl
  change get v 10 = get s 10 ||| (x ^^^ y) at valv
  rw [tag] at valv
  obtain ⟨f,walk,post⟩ := compare88 he ha i n lt next v V
    (ixv.trans (ixu.trans (ixC.trans (ixB.trans ix)))) (rowv.trans (rowu.trans (rowC.trans (rowB.trans row)))) valv
  exact ⟨f,first _ _ (second _ _ (stepu _ _ (stepv _ _ walk))),post⟩

private theorem compare72 {e : Env} {m : Lantern.Reference.Memory} {a : Args}
    (he : Entry m a) (ha : admitted e m a) (i n : Nat) (lt : i < a.count)
    (next : ∀ t, Ready e a 1 t → get t 9 = addr (i+1) → get t 0 = addr (atIndex a (i+1)) →
      Runs e m a t (search m a (i+1) n) (scan e m a (i+1) n))
    (s : State) (h : Ready e a 35 s) (ix : get s 9 = addr i)
    (row : get s 0 = addr (atIndex a i)) (tag : get s 10 =
      (addr (u64At m (atIndex a i+0)) ^^^ addr (u64At m (a.query+0))) |||
      (addr (u64At m (atIndex a i+8)) ^^^ addr (u64At m (a.query+8))) |||
      (addr (u64At m (atIndex a i+24)) ^^^ addr (u64At m (a.query+24))) |||
      (addr (u64At m (atIndex a i+32)) ^^^ addr (u64At m (a.query+32))) |||
      (addr (u64At m (atIndex a i+40)) ^^^ addr (u64At m (a.query+40))) |||
      (addr (u64At m (atIndex a i+48)) ^^^ addr (u64At m (a.query+48))) |||
      (addr (u64At m (atIndex a i+56)) ^^^ addr (u64At m (a.query+56))) |||
      (addr (u64At m (atIndex a i+64)) ^^^ addr (u64At m (a.query+64)))) :
    Runs e m a s (search m a i (n+1))
      (readLog e 35 (atIndex a i + 72) :: readLog e 36 (a.query+72) ::
      quiet e 37 :: quiet e 38 :: readLog e 39 (atIndex a i + 80) :: readLog e 40 (a.query+80) ::
      quiet e 41 :: quiet e 42 :: readLog e 43 (atIndex a i + 88) :: readLog e 44 (a.query+88) ::
      quiet e 45 :: quiet e 46 :: readLog e 47 (atIndex a i + 96) :: readLog e 48 (a.query+96) ::
      quiet e 49 :: quiet e 50 :: readLog e 51 (atIndex a i + 104) :: readLog e 52 (a.query+104) ::
      quiet e 53 :: quiet e 54 :: readLog e 55 (atIndex a i + 112) :: readLog e 56 (a.query+112) ::
      quiet e 57 :: quiet e 58 :: quiet e 59 :: quiet e 60 ::
        (if hit m a i then finishLog e a else
          readLog e 61 (a.query+120) :: quiet e 62 :: quiet e 63 :: quiet e 64 :: scan e m a (i+1) n)) := by
  let x := addr (u64At m (atIndex a i+72))
  let y := addr (u64At m (a.query+72))
  let b := (put s 11 x).advancePC
  let c := (put b 12 y).advancePC
  let u := (put c 11 (x ^^^ y)).advancePC
  let v := (put u 10 (get s 10 ||| (x ^^^ y))).advancePC
  obtain ⟨first,B,_,ixB,rowB⟩ := readStep ha h 11 0 72 (atIndex a i+72) (by decide) (by decide) rfl
    (by rw [row,← BitVec.ofNat_add]) (by
      intro j hj
      apply Or.inl
      rw [show atIndex a i + 72 = a.table + (i*a.stride+72) from Nat.add_assoc ..]
      exact addr_within_sub he.tableFit (by have := fitAt he lt;omega : i*a.stride+72+8 ≤ a.count*a.stride) hj)
  obtain ⟨second,C,_,ixC,rowC⟩ := readStep ha (s:=b) B 12 1 72 (a.query+72) (by decide) (by decide) rfl
    (by rw [B.right,← BitVec.ofNat_add]) (fun _ hj => Or.inr (addr_within_sub he.queryFit (by decide : 72+8 ≤ 128) hj))
  have evalu : e.prog.evalInst stateDiff c = u := by
    have eq (s : State) : e.prog.evalInst stateDiff s =
        (put s 11 (get s 11 ^^^ get s 12)).advancePC := by
      simp [Program.evalInst,execInstWithSvc,shiftVal,shift64,evalLogical,State.readReg,State.writeReg]
    rw [eq]
    simp (config := {decide := true}) only [b,c,u,v,getNext,getPutOther,getPutSame]
    <;> rfl
  obtain ⟨stepu,U,valu,ixu,rowu⟩ := logicalStep ha (s := c) C 11 (x ^^^ y)
    (by decide) (by decide) stateDiff rfl evalu (Event.mk.injEq .. |>.mpr ⟨C.pc,h.sp,rfl,rfl⟩) rfl rfl
  have evalv : e.prog.evalInst combine u = v := by
    have eq (s : State) : e.prog.evalInst combine s =
        (put s 10 (get s 10 ||| get s 11)).advancePC := by
      simp [Program.evalInst,execInstWithSvc,shiftVal,shift64,evalLogical,State.readReg,State.writeReg]
    rw [eq]
    simp (config := {decide := true}) only [b,c,u,v,getNext,getPutOther,getPutSame]
    <;> rfl
  obtain ⟨stepv,V,valv,ixv,rowv⟩ := logicalStep ha (s := u) U 10 (get s 10 ||| (x ^^^ y))
    (by decide) (by decide) combine rfl evalv (Event.mk.injEq .. |>.mpr ⟨U.pc,h.sp,rfl,rfl⟩) rfl rfl
  change get v 10 = get s 10 ||| (x ^^^ y) at valv
  rw [tag] at valv
  obtain ⟨f,walk,post⟩ := compare80 he ha i n lt next v V
    (ixv.trans (ixu.trans (ixC.trans (ixB.trans ix)))) (rowv.trans (rowu.trans (rowC.trans (rowB.trans row)))) valv
  exact ⟨f,first _ _ (second _ _ (stepu _ _ (stepv _ _ walk))),post⟩

private theorem compare64 {e : Env} {m : Lantern.Reference.Memory} {a : Args}
    (he : Entry m a) (ha : admitted e m a) (i n : Nat) (lt : i < a.count)
    (next : ∀ t, Ready e a 1 t → get t 9 = addr (i+1) → get t 0 = addr (atIndex a (i+1)) →
      Runs e m a t (search m a (i+1) n) (scan e m a (i+1) n))
    (s : State) (h : Ready e a 31 s) (ix : get s 9 = addr i)
    (row : get s 0 = addr (atIndex a i)) (tag : get s 10 =
      (addr (u64At m (atIndex a i+0)) ^^^ addr (u64At m (a.query+0))) |||
      (addr (u64At m (atIndex a i+8)) ^^^ addr (u64At m (a.query+8))) |||
      (addr (u64At m (atIndex a i+24)) ^^^ addr (u64At m (a.query+24))) |||
      (addr (u64At m (atIndex a i+32)) ^^^ addr (u64At m (a.query+32))) |||
      (addr (u64At m (atIndex a i+40)) ^^^ addr (u64At m (a.query+40))) |||
      (addr (u64At m (atIndex a i+48)) ^^^ addr (u64At m (a.query+48))) |||
      (addr (u64At m (atIndex a i+56)) ^^^ addr (u64At m (a.query+56)))) :
    Runs e m a s (search m a i (n+1))
      (readLog e 31 (atIndex a i + 64) :: readLog e 32 (a.query+64) ::
      quiet e 33 :: quiet e 34 :: readLog e 35 (atIndex a i + 72) :: readLog e 36 (a.query+72) ::
      quiet e 37 :: quiet e 38 :: readLog e 39 (atIndex a i + 80) :: readLog e 40 (a.query+80) ::
      quiet e 41 :: quiet e 42 :: readLog e 43 (atIndex a i + 88) :: readLog e 44 (a.query+88) ::
      quiet e 45 :: quiet e 46 :: readLog e 47 (atIndex a i + 96) :: readLog e 48 (a.query+96) ::
      quiet e 49 :: quiet e 50 :: readLog e 51 (atIndex a i + 104) :: readLog e 52 (a.query+104) ::
      quiet e 53 :: quiet e 54 :: readLog e 55 (atIndex a i + 112) :: readLog e 56 (a.query+112) ::
      quiet e 57 :: quiet e 58 :: quiet e 59 :: quiet e 60 ::
        (if hit m a i then finishLog e a else
          readLog e 61 (a.query+120) :: quiet e 62 :: quiet e 63 :: quiet e 64 :: scan e m a (i+1) n)) := by
  let x := addr (u64At m (atIndex a i+64))
  let y := addr (u64At m (a.query+64))
  let b := (put s 11 x).advancePC
  let c := (put b 12 y).advancePC
  let u := (put c 11 (x ^^^ y)).advancePC
  let v := (put u 10 (get s 10 ||| (x ^^^ y))).advancePC
  obtain ⟨first,B,_,ixB,rowB⟩ := readStep ha h 11 0 64 (atIndex a i+64) (by decide) (by decide) rfl
    (by rw [row,← BitVec.ofNat_add]) (by
      intro j hj
      apply Or.inl
      rw [show atIndex a i + 64 = a.table + (i*a.stride+64) from Nat.add_assoc ..]
      exact addr_within_sub he.tableFit (by have := fitAt he lt;omega : i*a.stride+64+8 ≤ a.count*a.stride) hj)
  obtain ⟨second,C,_,ixC,rowC⟩ := readStep ha (s:=b) B 12 1 64 (a.query+64) (by decide) (by decide) rfl
    (by rw [B.right,← BitVec.ofNat_add]) (fun _ hj => Or.inr (addr_within_sub he.queryFit (by decide : 64+8 ≤ 128) hj))
  have evalu : e.prog.evalInst stateDiff c = u := by
    have eq (s : State) : e.prog.evalInst stateDiff s =
        (put s 11 (get s 11 ^^^ get s 12)).advancePC := by
      simp [Program.evalInst,execInstWithSvc,shiftVal,shift64,evalLogical,State.readReg,State.writeReg]
    rw [eq]
    simp (config := {decide := true}) only [b,c,u,v,getNext,getPutOther,getPutSame]
    <;> rfl
  obtain ⟨stepu,U,valu,ixu,rowu⟩ := logicalStep ha (s := c) C 11 (x ^^^ y)
    (by decide) (by decide) stateDiff rfl evalu (Event.mk.injEq .. |>.mpr ⟨C.pc,h.sp,rfl,rfl⟩) rfl rfl
  have evalv : e.prog.evalInst combine u = v := by
    have eq (s : State) : e.prog.evalInst combine s =
        (put s 10 (get s 10 ||| get s 11)).advancePC := by
      simp [Program.evalInst,execInstWithSvc,shiftVal,shift64,evalLogical,State.readReg,State.writeReg]
    rw [eq]
    simp (config := {decide := true}) only [b,c,u,v,getNext,getPutOther,getPutSame]
    <;> rfl
  obtain ⟨stepv,V,valv,ixv,rowv⟩ := logicalStep ha (s := u) U 10 (get s 10 ||| (x ^^^ y))
    (by decide) (by decide) combine rfl evalv (Event.mk.injEq .. |>.mpr ⟨U.pc,h.sp,rfl,rfl⟩) rfl rfl
  change get v 10 = get s 10 ||| (x ^^^ y) at valv
  rw [tag] at valv
  obtain ⟨f,walk,post⟩ := compare72 he ha i n lt next v V
    (ixv.trans (ixu.trans (ixC.trans (ixB.trans ix)))) (rowv.trans (rowu.trans (rowC.trans (rowB.trans row)))) valv
  exact ⟨f,first _ _ (second _ _ (stepu _ _ (stepv _ _ walk))),post⟩

private theorem compare56 {e : Env} {m : Lantern.Reference.Memory} {a : Args}
    (he : Entry m a) (ha : admitted e m a) (i n : Nat) (lt : i < a.count)
    (next : ∀ t, Ready e a 1 t → get t 9 = addr (i+1) → get t 0 = addr (atIndex a (i+1)) →
      Runs e m a t (search m a (i+1) n) (scan e m a (i+1) n))
    (s : State) (h : Ready e a 27 s) (ix : get s 9 = addr i)
    (row : get s 0 = addr (atIndex a i)) (tag : get s 10 =
      (addr (u64At m (atIndex a i+0)) ^^^ addr (u64At m (a.query+0))) |||
      (addr (u64At m (atIndex a i+8)) ^^^ addr (u64At m (a.query+8))) |||
      (addr (u64At m (atIndex a i+24)) ^^^ addr (u64At m (a.query+24))) |||
      (addr (u64At m (atIndex a i+32)) ^^^ addr (u64At m (a.query+32))) |||
      (addr (u64At m (atIndex a i+40)) ^^^ addr (u64At m (a.query+40))) |||
      (addr (u64At m (atIndex a i+48)) ^^^ addr (u64At m (a.query+48)))) :
    Runs e m a s (search m a i (n+1))
      (readLog e 27 (atIndex a i + 56) :: readLog e 28 (a.query+56) ::
      quiet e 29 :: quiet e 30 :: readLog e 31 (atIndex a i + 64) :: readLog e 32 (a.query+64) ::
      quiet e 33 :: quiet e 34 :: readLog e 35 (atIndex a i + 72) :: readLog e 36 (a.query+72) ::
      quiet e 37 :: quiet e 38 :: readLog e 39 (atIndex a i + 80) :: readLog e 40 (a.query+80) ::
      quiet e 41 :: quiet e 42 :: readLog e 43 (atIndex a i + 88) :: readLog e 44 (a.query+88) ::
      quiet e 45 :: quiet e 46 :: readLog e 47 (atIndex a i + 96) :: readLog e 48 (a.query+96) ::
      quiet e 49 :: quiet e 50 :: readLog e 51 (atIndex a i + 104) :: readLog e 52 (a.query+104) ::
      quiet e 53 :: quiet e 54 :: readLog e 55 (atIndex a i + 112) :: readLog e 56 (a.query+112) ::
      quiet e 57 :: quiet e 58 :: quiet e 59 :: quiet e 60 ::
        (if hit m a i then finishLog e a else
          readLog e 61 (a.query+120) :: quiet e 62 :: quiet e 63 :: quiet e 64 :: scan e m a (i+1) n)) := by
  let x := addr (u64At m (atIndex a i+56))
  let y := addr (u64At m (a.query+56))
  let b := (put s 11 x).advancePC
  let c := (put b 12 y).advancePC
  let u := (put c 11 (x ^^^ y)).advancePC
  let v := (put u 10 (get s 10 ||| (x ^^^ y))).advancePC
  obtain ⟨first,B,_,ixB,rowB⟩ := readStep ha h 11 0 56 (atIndex a i+56) (by decide) (by decide) rfl
    (by rw [row,← BitVec.ofNat_add]) (by
      intro j hj
      apply Or.inl
      rw [show atIndex a i + 56 = a.table + (i*a.stride+56) from Nat.add_assoc ..]
      exact addr_within_sub he.tableFit (by have := fitAt he lt;omega : i*a.stride+56+8 ≤ a.count*a.stride) hj)
  obtain ⟨second,C,_,ixC,rowC⟩ := readStep ha (s:=b) B 12 1 56 (a.query+56) (by decide) (by decide) rfl
    (by rw [B.right,← BitVec.ofNat_add]) (fun _ hj => Or.inr (addr_within_sub he.queryFit (by decide : 56+8 ≤ 128) hj))
  have evalu : e.prog.evalInst stateDiff c = u := by
    have eq (s : State) : e.prog.evalInst stateDiff s =
        (put s 11 (get s 11 ^^^ get s 12)).advancePC := by
      simp [Program.evalInst,execInstWithSvc,shiftVal,shift64,evalLogical,State.readReg,State.writeReg]
    rw [eq]
    simp (config := {decide := true}) only [b,c,u,v,getNext,getPutOther,getPutSame]
    <;> rfl
  obtain ⟨stepu,U,valu,ixu,rowu⟩ := logicalStep ha (s := c) C 11 (x ^^^ y)
    (by decide) (by decide) stateDiff rfl evalu (Event.mk.injEq .. |>.mpr ⟨C.pc,h.sp,rfl,rfl⟩) rfl rfl
  have evalv : e.prog.evalInst combine u = v := by
    have eq (s : State) : e.prog.evalInst combine s =
        (put s 10 (get s 10 ||| get s 11)).advancePC := by
      simp [Program.evalInst,execInstWithSvc,shiftVal,shift64,evalLogical,State.readReg,State.writeReg]
    rw [eq]
    simp (config := {decide := true}) only [b,c,u,v,getNext,getPutOther,getPutSame]
    <;> rfl
  obtain ⟨stepv,V,valv,ixv,rowv⟩ := logicalStep ha (s := u) U 10 (get s 10 ||| (x ^^^ y))
    (by decide) (by decide) combine rfl evalv (Event.mk.injEq .. |>.mpr ⟨U.pc,h.sp,rfl,rfl⟩) rfl rfl
  change get v 10 = get s 10 ||| (x ^^^ y) at valv
  rw [tag] at valv
  obtain ⟨f,walk,post⟩ := compare64 he ha i n lt next v V
    (ixv.trans (ixu.trans (ixC.trans (ixB.trans ix)))) (rowv.trans (rowu.trans (rowC.trans (rowB.trans row)))) valv
  exact ⟨f,first _ _ (second _ _ (stepu _ _ (stepv _ _ walk))),post⟩

private theorem compare48 {e : Env} {m : Lantern.Reference.Memory} {a : Args}
    (he : Entry m a) (ha : admitted e m a) (i n : Nat) (lt : i < a.count)
    (next : ∀ t, Ready e a 1 t → get t 9 = addr (i+1) → get t 0 = addr (atIndex a (i+1)) →
      Runs e m a t (search m a (i+1) n) (scan e m a (i+1) n))
    (s : State) (h : Ready e a 23 s) (ix : get s 9 = addr i)
    (row : get s 0 = addr (atIndex a i)) (tag : get s 10 =
      (addr (u64At m (atIndex a i+0)) ^^^ addr (u64At m (a.query+0))) |||
      (addr (u64At m (atIndex a i+8)) ^^^ addr (u64At m (a.query+8))) |||
      (addr (u64At m (atIndex a i+24)) ^^^ addr (u64At m (a.query+24))) |||
      (addr (u64At m (atIndex a i+32)) ^^^ addr (u64At m (a.query+32))) |||
      (addr (u64At m (atIndex a i+40)) ^^^ addr (u64At m (a.query+40)))) :
    Runs e m a s (search m a i (n+1))
      (readLog e 23 (atIndex a i + 48) :: readLog e 24 (a.query+48) ::
      quiet e 25 :: quiet e 26 :: readLog e 27 (atIndex a i + 56) :: readLog e 28 (a.query+56) ::
      quiet e 29 :: quiet e 30 :: readLog e 31 (atIndex a i + 64) :: readLog e 32 (a.query+64) ::
      quiet e 33 :: quiet e 34 :: readLog e 35 (atIndex a i + 72) :: readLog e 36 (a.query+72) ::
      quiet e 37 :: quiet e 38 :: readLog e 39 (atIndex a i + 80) :: readLog e 40 (a.query+80) ::
      quiet e 41 :: quiet e 42 :: readLog e 43 (atIndex a i + 88) :: readLog e 44 (a.query+88) ::
      quiet e 45 :: quiet e 46 :: readLog e 47 (atIndex a i + 96) :: readLog e 48 (a.query+96) ::
      quiet e 49 :: quiet e 50 :: readLog e 51 (atIndex a i + 104) :: readLog e 52 (a.query+104) ::
      quiet e 53 :: quiet e 54 :: readLog e 55 (atIndex a i + 112) :: readLog e 56 (a.query+112) ::
      quiet e 57 :: quiet e 58 :: quiet e 59 :: quiet e 60 ::
        (if hit m a i then finishLog e a else
          readLog e 61 (a.query+120) :: quiet e 62 :: quiet e 63 :: quiet e 64 :: scan e m a (i+1) n)) := by
  let x := addr (u64At m (atIndex a i+48))
  let y := addr (u64At m (a.query+48))
  let b := (put s 11 x).advancePC
  let c := (put b 12 y).advancePC
  let u := (put c 11 (x ^^^ y)).advancePC
  let v := (put u 10 (get s 10 ||| (x ^^^ y))).advancePC
  obtain ⟨first,B,_,ixB,rowB⟩ := readStep ha h 11 0 48 (atIndex a i+48) (by decide) (by decide) rfl
    (by rw [row,← BitVec.ofNat_add]) (by
      intro j hj
      apply Or.inl
      rw [show atIndex a i + 48 = a.table + (i*a.stride+48) from Nat.add_assoc ..]
      exact addr_within_sub he.tableFit (by have := fitAt he lt;omega : i*a.stride+48+8 ≤ a.count*a.stride) hj)
  obtain ⟨second,C,_,ixC,rowC⟩ := readStep ha (s:=b) B 12 1 48 (a.query+48) (by decide) (by decide) rfl
    (by rw [B.right,← BitVec.ofNat_add]) (fun _ hj => Or.inr (addr_within_sub he.queryFit (by decide : 48+8 ≤ 128) hj))
  have evalu : e.prog.evalInst stateDiff c = u := by
    have eq (s : State) : e.prog.evalInst stateDiff s =
        (put s 11 (get s 11 ^^^ get s 12)).advancePC := by
      simp [Program.evalInst,execInstWithSvc,shiftVal,shift64,evalLogical,State.readReg,State.writeReg]
    rw [eq]
    simp (config := {decide := true}) only [b,c,u,v,getNext,getPutOther,getPutSame]
    <;> rfl
  obtain ⟨stepu,U,valu,ixu,rowu⟩ := logicalStep ha (s := c) C 11 (x ^^^ y)
    (by decide) (by decide) stateDiff rfl evalu (Event.mk.injEq .. |>.mpr ⟨C.pc,h.sp,rfl,rfl⟩) rfl rfl
  have evalv : e.prog.evalInst combine u = v := by
    have eq (s : State) : e.prog.evalInst combine s =
        (put s 10 (get s 10 ||| get s 11)).advancePC := by
      simp [Program.evalInst,execInstWithSvc,shiftVal,shift64,evalLogical,State.readReg,State.writeReg]
    rw [eq]
    simp (config := {decide := true}) only [b,c,u,v,getNext,getPutOther,getPutSame]
    <;> rfl
  obtain ⟨stepv,V,valv,ixv,rowv⟩ := logicalStep ha (s := u) U 10 (get s 10 ||| (x ^^^ y))
    (by decide) (by decide) combine rfl evalv (Event.mk.injEq .. |>.mpr ⟨U.pc,h.sp,rfl,rfl⟩) rfl rfl
  change get v 10 = get s 10 ||| (x ^^^ y) at valv
  rw [tag] at valv
  obtain ⟨f,walk,post⟩ := compare56 he ha i n lt next v V
    (ixv.trans (ixu.trans (ixC.trans (ixB.trans ix)))) (rowv.trans (rowu.trans (rowC.trans (rowB.trans row)))) valv
  exact ⟨f,first _ _ (second _ _ (stepu _ _ (stepv _ _ walk))),post⟩

private theorem compare40 {e : Env} {m : Lantern.Reference.Memory} {a : Args}
    (he : Entry m a) (ha : admitted e m a) (i n : Nat) (lt : i < a.count)
    (next : ∀ t, Ready e a 1 t → get t 9 = addr (i+1) → get t 0 = addr (atIndex a (i+1)) →
      Runs e m a t (search m a (i+1) n) (scan e m a (i+1) n))
    (s : State) (h : Ready e a 19 s) (ix : get s 9 = addr i)
    (row : get s 0 = addr (atIndex a i)) (tag : get s 10 =
      (addr (u64At m (atIndex a i+0)) ^^^ addr (u64At m (a.query+0))) |||
      (addr (u64At m (atIndex a i+8)) ^^^ addr (u64At m (a.query+8))) |||
      (addr (u64At m (atIndex a i+24)) ^^^ addr (u64At m (a.query+24))) |||
      (addr (u64At m (atIndex a i+32)) ^^^ addr (u64At m (a.query+32)))) :
    Runs e m a s (search m a i (n+1))
      (readLog e 19 (atIndex a i + 40) :: readLog e 20 (a.query+40) ::
      quiet e 21 :: quiet e 22 :: readLog e 23 (atIndex a i + 48) :: readLog e 24 (a.query+48) ::
      quiet e 25 :: quiet e 26 :: readLog e 27 (atIndex a i + 56) :: readLog e 28 (a.query+56) ::
      quiet e 29 :: quiet e 30 :: readLog e 31 (atIndex a i + 64) :: readLog e 32 (a.query+64) ::
      quiet e 33 :: quiet e 34 :: readLog e 35 (atIndex a i + 72) :: readLog e 36 (a.query+72) ::
      quiet e 37 :: quiet e 38 :: readLog e 39 (atIndex a i + 80) :: readLog e 40 (a.query+80) ::
      quiet e 41 :: quiet e 42 :: readLog e 43 (atIndex a i + 88) :: readLog e 44 (a.query+88) ::
      quiet e 45 :: quiet e 46 :: readLog e 47 (atIndex a i + 96) :: readLog e 48 (a.query+96) ::
      quiet e 49 :: quiet e 50 :: readLog e 51 (atIndex a i + 104) :: readLog e 52 (a.query+104) ::
      quiet e 53 :: quiet e 54 :: readLog e 55 (atIndex a i + 112) :: readLog e 56 (a.query+112) ::
      quiet e 57 :: quiet e 58 :: quiet e 59 :: quiet e 60 ::
        (if hit m a i then finishLog e a else
          readLog e 61 (a.query+120) :: quiet e 62 :: quiet e 63 :: quiet e 64 :: scan e m a (i+1) n)) := by
  let x := addr (u64At m (atIndex a i+40))
  let y := addr (u64At m (a.query+40))
  let b := (put s 11 x).advancePC
  let c := (put b 12 y).advancePC
  let u := (put c 11 (x ^^^ y)).advancePC
  let v := (put u 10 (get s 10 ||| (x ^^^ y))).advancePC
  obtain ⟨first,B,_,ixB,rowB⟩ := readStep ha h 11 0 40 (atIndex a i+40) (by decide) (by decide) rfl
    (by rw [row,← BitVec.ofNat_add]) (by
      intro j hj
      apply Or.inl
      rw [show atIndex a i + 40 = a.table + (i*a.stride+40) from Nat.add_assoc ..]
      exact addr_within_sub he.tableFit (by have := fitAt he lt;omega : i*a.stride+40+8 ≤ a.count*a.stride) hj)
  obtain ⟨second,C,_,ixC,rowC⟩ := readStep ha (s:=b) B 12 1 40 (a.query+40) (by decide) (by decide) rfl
    (by rw [B.right,← BitVec.ofNat_add]) (fun _ hj => Or.inr (addr_within_sub he.queryFit (by decide : 40+8 ≤ 128) hj))
  have evalu : e.prog.evalInst stateDiff c = u := by
    have eq (s : State) : e.prog.evalInst stateDiff s =
        (put s 11 (get s 11 ^^^ get s 12)).advancePC := by
      simp [Program.evalInst,execInstWithSvc,shiftVal,shift64,evalLogical,State.readReg,State.writeReg]
    rw [eq]
    simp (config := {decide := true}) only [b,c,u,v,getNext,getPutOther,getPutSame]
    <;> rfl
  obtain ⟨stepu,U,valu,ixu,rowu⟩ := logicalStep ha (s := c) C 11 (x ^^^ y)
    (by decide) (by decide) stateDiff rfl evalu (Event.mk.injEq .. |>.mpr ⟨C.pc,h.sp,rfl,rfl⟩) rfl rfl
  have evalv : e.prog.evalInst combine u = v := by
    have eq (s : State) : e.prog.evalInst combine s =
        (put s 10 (get s 10 ||| get s 11)).advancePC := by
      simp [Program.evalInst,execInstWithSvc,shiftVal,shift64,evalLogical,State.readReg,State.writeReg]
    rw [eq]
    simp (config := {decide := true}) only [b,c,u,v,getNext,getPutOther,getPutSame]
    <;> rfl
  obtain ⟨stepv,V,valv,ixv,rowv⟩ := logicalStep ha (s := u) U 10 (get s 10 ||| (x ^^^ y))
    (by decide) (by decide) combine rfl evalv (Event.mk.injEq .. |>.mpr ⟨U.pc,h.sp,rfl,rfl⟩) rfl rfl
  change get v 10 = get s 10 ||| (x ^^^ y) at valv
  rw [tag] at valv
  obtain ⟨f,walk,post⟩ := compare48 he ha i n lt next v V
    (ixv.trans (ixu.trans (ixC.trans (ixB.trans ix)))) (rowv.trans (rowu.trans (rowC.trans (rowB.trans row)))) valv
  exact ⟨f,first _ _ (second _ _ (stepu _ _ (stepv _ _ walk))),post⟩

private theorem compare32 {e : Env} {m : Lantern.Reference.Memory} {a : Args}
    (he : Entry m a) (ha : admitted e m a) (i n : Nat) (lt : i < a.count)
    (next : ∀ t, Ready e a 1 t → get t 9 = addr (i+1) → get t 0 = addr (atIndex a (i+1)) →
      Runs e m a t (search m a (i+1) n) (scan e m a (i+1) n))
    (s : State) (h : Ready e a 15 s) (ix : get s 9 = addr i)
    (row : get s 0 = addr (atIndex a i)) (tag : get s 10 =
      (addr (u64At m (atIndex a i+0)) ^^^ addr (u64At m (a.query+0))) |||
      (addr (u64At m (atIndex a i+8)) ^^^ addr (u64At m (a.query+8))) |||
      (addr (u64At m (atIndex a i+24)) ^^^ addr (u64At m (a.query+24)))) :
    Runs e m a s (search m a i (n+1))
      (readLog e 15 (atIndex a i + 32) :: readLog e 16 (a.query+32) ::
      quiet e 17 :: quiet e 18 :: readLog e 19 (atIndex a i + 40) :: readLog e 20 (a.query+40) ::
      quiet e 21 :: quiet e 22 :: readLog e 23 (atIndex a i + 48) :: readLog e 24 (a.query+48) ::
      quiet e 25 :: quiet e 26 :: readLog e 27 (atIndex a i + 56) :: readLog e 28 (a.query+56) ::
      quiet e 29 :: quiet e 30 :: readLog e 31 (atIndex a i + 64) :: readLog e 32 (a.query+64) ::
      quiet e 33 :: quiet e 34 :: readLog e 35 (atIndex a i + 72) :: readLog e 36 (a.query+72) ::
      quiet e 37 :: quiet e 38 :: readLog e 39 (atIndex a i + 80) :: readLog e 40 (a.query+80) ::
      quiet e 41 :: quiet e 42 :: readLog e 43 (atIndex a i + 88) :: readLog e 44 (a.query+88) ::
      quiet e 45 :: quiet e 46 :: readLog e 47 (atIndex a i + 96) :: readLog e 48 (a.query+96) ::
      quiet e 49 :: quiet e 50 :: readLog e 51 (atIndex a i + 104) :: readLog e 52 (a.query+104) ::
      quiet e 53 :: quiet e 54 :: readLog e 55 (atIndex a i + 112) :: readLog e 56 (a.query+112) ::
      quiet e 57 :: quiet e 58 :: quiet e 59 :: quiet e 60 ::
        (if hit m a i then finishLog e a else
          readLog e 61 (a.query+120) :: quiet e 62 :: quiet e 63 :: quiet e 64 :: scan e m a (i+1) n)) := by
  let x := addr (u64At m (atIndex a i+32))
  let y := addr (u64At m (a.query+32))
  let b := (put s 11 x).advancePC
  let c := (put b 12 y).advancePC
  let u := (put c 11 (x ^^^ y)).advancePC
  let v := (put u 10 (get s 10 ||| (x ^^^ y))).advancePC
  obtain ⟨first,B,_,ixB,rowB⟩ := readStep ha h 11 0 32 (atIndex a i+32) (by decide) (by decide) rfl
    (by rw [row,← BitVec.ofNat_add]) (by
      intro j hj
      apply Or.inl
      rw [show atIndex a i + 32 = a.table + (i*a.stride+32) from Nat.add_assoc ..]
      exact addr_within_sub he.tableFit (by have := fitAt he lt;omega : i*a.stride+32+8 ≤ a.count*a.stride) hj)
  obtain ⟨second,C,_,ixC,rowC⟩ := readStep ha (s:=b) B 12 1 32 (a.query+32) (by decide) (by decide) rfl
    (by rw [B.right,← BitVec.ofNat_add]) (fun _ hj => Or.inr (addr_within_sub he.queryFit (by decide : 32+8 ≤ 128) hj))
  have evalu : e.prog.evalInst stateDiff c = u := by
    have eq (s : State) : e.prog.evalInst stateDiff s =
        (put s 11 (get s 11 ^^^ get s 12)).advancePC := by
      simp [Program.evalInst,execInstWithSvc,shiftVal,shift64,evalLogical,State.readReg,State.writeReg]
    rw [eq]
    simp (config := {decide := true}) only [b,c,u,v,getNext,getPutOther,getPutSame]
    <;> rfl
  obtain ⟨stepu,U,valu,ixu,rowu⟩ := logicalStep ha (s := c) C 11 (x ^^^ y)
    (by decide) (by decide) stateDiff rfl evalu (Event.mk.injEq .. |>.mpr ⟨C.pc,h.sp,rfl,rfl⟩) rfl rfl
  have evalv : e.prog.evalInst combine u = v := by
    have eq (s : State) : e.prog.evalInst combine s =
        (put s 10 (get s 10 ||| get s 11)).advancePC := by
      simp [Program.evalInst,execInstWithSvc,shiftVal,shift64,evalLogical,State.readReg,State.writeReg]
    rw [eq]
    simp (config := {decide := true}) only [b,c,u,v,getNext,getPutOther,getPutSame]
    <;> rfl
  obtain ⟨stepv,V,valv,ixv,rowv⟩ := logicalStep ha (s := u) U 10 (get s 10 ||| (x ^^^ y))
    (by decide) (by decide) combine rfl evalv (Event.mk.injEq .. |>.mpr ⟨U.pc,h.sp,rfl,rfl⟩) rfl rfl
  change get v 10 = get s 10 ||| (x ^^^ y) at valv
  rw [tag] at valv
  obtain ⟨f,walk,post⟩ := compare40 he ha i n lt next v V
    (ixv.trans (ixu.trans (ixC.trans (ixB.trans ix)))) (rowv.trans (rowu.trans (rowC.trans (rowB.trans row)))) valv
  exact ⟨f,first _ _ (second _ _ (stepu _ _ (stepv _ _ walk))),post⟩

private theorem compare24 {e : Env} {m : Lantern.Reference.Memory} {a : Args}
    (he : Entry m a) (ha : admitted e m a) (i n : Nat) (lt : i < a.count)
    (next : ∀ t, Ready e a 1 t → get t 9 = addr (i+1) → get t 0 = addr (atIndex a (i+1)) →
      Runs e m a t (search m a (i+1) n) (scan e m a (i+1) n))
    (s : State) (h : Ready e a 11 s) (ix : get s 9 = addr i)
    (row : get s 0 = addr (atIndex a i)) (tag : get s 10 =
      (addr (u64At m (atIndex a i+0)) ^^^ addr (u64At m (a.query+0))) |||
      (addr (u64At m (atIndex a i+8)) ^^^ addr (u64At m (a.query+8)))) :
    Runs e m a s (search m a i (n+1))
      (readLog e 11 (atIndex a i + 24) :: readLog e 12 (a.query+24) ::
      quiet e 13 :: quiet e 14 :: readLog e 15 (atIndex a i + 32) :: readLog e 16 (a.query+32) ::
      quiet e 17 :: quiet e 18 :: readLog e 19 (atIndex a i + 40) :: readLog e 20 (a.query+40) ::
      quiet e 21 :: quiet e 22 :: readLog e 23 (atIndex a i + 48) :: readLog e 24 (a.query+48) ::
      quiet e 25 :: quiet e 26 :: readLog e 27 (atIndex a i + 56) :: readLog e 28 (a.query+56) ::
      quiet e 29 :: quiet e 30 :: readLog e 31 (atIndex a i + 64) :: readLog e 32 (a.query+64) ::
      quiet e 33 :: quiet e 34 :: readLog e 35 (atIndex a i + 72) :: readLog e 36 (a.query+72) ::
      quiet e 37 :: quiet e 38 :: readLog e 39 (atIndex a i + 80) :: readLog e 40 (a.query+80) ::
      quiet e 41 :: quiet e 42 :: readLog e 43 (atIndex a i + 88) :: readLog e 44 (a.query+88) ::
      quiet e 45 :: quiet e 46 :: readLog e 47 (atIndex a i + 96) :: readLog e 48 (a.query+96) ::
      quiet e 49 :: quiet e 50 :: readLog e 51 (atIndex a i + 104) :: readLog e 52 (a.query+104) ::
      quiet e 53 :: quiet e 54 :: readLog e 55 (atIndex a i + 112) :: readLog e 56 (a.query+112) ::
      quiet e 57 :: quiet e 58 :: quiet e 59 :: quiet e 60 ::
        (if hit m a i then finishLog e a else
          readLog e 61 (a.query+120) :: quiet e 62 :: quiet e 63 :: quiet e 64 :: scan e m a (i+1) n)) := by
  let x := addr (u64At m (atIndex a i+24))
  let y := addr (u64At m (a.query+24))
  let b := (put s 11 x).advancePC
  let c := (put b 12 y).advancePC
  let u := (put c 11 (x ^^^ y)).advancePC
  let v := (put u 10 (get s 10 ||| (x ^^^ y))).advancePC
  obtain ⟨first,B,_,ixB,rowB⟩ := readStep ha h 11 0 24 (atIndex a i+24) (by decide) (by decide) rfl
    (by rw [row,← BitVec.ofNat_add]) (by
      intro j hj
      apply Or.inl
      rw [show atIndex a i + 24 = a.table + (i*a.stride+24) from Nat.add_assoc ..]
      exact addr_within_sub he.tableFit (by have := fitAt he lt;omega : i*a.stride+24+8 ≤ a.count*a.stride) hj)
  obtain ⟨second,C,_,ixC,rowC⟩ := readStep ha (s:=b) B 12 1 24 (a.query+24) (by decide) (by decide) rfl
    (by rw [B.right,← BitVec.ofNat_add]) (fun _ hj => Or.inr (addr_within_sub he.queryFit (by decide : 24+8 ≤ 128) hj))
  have evalu : e.prog.evalInst stateDiff c = u := by
    have eq (s : State) : e.prog.evalInst stateDiff s =
        (put s 11 (get s 11 ^^^ get s 12)).advancePC := by
      simp [Program.evalInst,execInstWithSvc,shiftVal,shift64,evalLogical,State.readReg,State.writeReg]
    rw [eq]
    simp (config := {decide := true}) only [b,c,u,v,getNext,getPutOther,getPutSame]
    <;> rfl
  obtain ⟨stepu,U,valu,ixu,rowu⟩ := logicalStep ha (s := c) C 11 (x ^^^ y)
    (by decide) (by decide) stateDiff rfl evalu (Event.mk.injEq .. |>.mpr ⟨C.pc,h.sp,rfl,rfl⟩) rfl rfl
  have evalv : e.prog.evalInst combine u = v := by
    have eq (s : State) : e.prog.evalInst combine s =
        (put s 10 (get s 10 ||| get s 11)).advancePC := by
      simp [Program.evalInst,execInstWithSvc,shiftVal,shift64,evalLogical,State.readReg,State.writeReg]
    rw [eq]
    simp (config := {decide := true}) only [b,c,u,v,getNext,getPutOther,getPutSame]
    <;> rfl
  obtain ⟨stepv,V,valv,ixv,rowv⟩ := logicalStep ha (s := u) U 10 (get s 10 ||| (x ^^^ y))
    (by decide) (by decide) combine rfl evalv (Event.mk.injEq .. |>.mpr ⟨U.pc,h.sp,rfl,rfl⟩) rfl rfl
  change get v 10 = get s 10 ||| (x ^^^ y) at valv
  rw [tag] at valv
  obtain ⟨f,walk,post⟩ := compare32 he ha i n lt next v V
    (ixv.trans (ixu.trans (ixC.trans (ixB.trans ix)))) (rowv.trans (rowu.trans (rowC.trans (rowB.trans row)))) valv
  exact ⟨f,first _ _ (second _ _ (stepu _ _ (stepv _ _ walk))),post⟩

private theorem compare8 {e : Env} {m : Lantern.Reference.Memory} {a : Args}
    (he : Entry m a) (ha : admitted e m a) (i n : Nat) (lt : i < a.count)
    (next : ∀ t, Ready e a 1 t → get t 9 = addr (i+1) → get t 0 = addr (atIndex a (i+1)) →
      Runs e m a t (search m a (i+1) n) (scan e m a (i+1) n))
    (s : State) (h : Ready e a 7 s) (ix : get s 9 = addr i)
    (row : get s 0 = addr (atIndex a i)) (tag : get s 10 =
      (addr (u64At m (atIndex a i+0)) ^^^ addr (u64At m (a.query+0)))) :
    Runs e m a s (search m a i (n+1))
      (readLog e 7 (atIndex a i + 8) :: readLog e 8 (a.query+8) ::
      quiet e 9 :: quiet e 10 :: readLog e 11 (atIndex a i + 24) :: readLog e 12 (a.query+24) ::
      quiet e 13 :: quiet e 14 :: readLog e 15 (atIndex a i + 32) :: readLog e 16 (a.query+32) ::
      quiet e 17 :: quiet e 18 :: readLog e 19 (atIndex a i + 40) :: readLog e 20 (a.query+40) ::
      quiet e 21 :: quiet e 22 :: readLog e 23 (atIndex a i + 48) :: readLog e 24 (a.query+48) ::
      quiet e 25 :: quiet e 26 :: readLog e 27 (atIndex a i + 56) :: readLog e 28 (a.query+56) ::
      quiet e 29 :: quiet e 30 :: readLog e 31 (atIndex a i + 64) :: readLog e 32 (a.query+64) ::
      quiet e 33 :: quiet e 34 :: readLog e 35 (atIndex a i + 72) :: readLog e 36 (a.query+72) ::
      quiet e 37 :: quiet e 38 :: readLog e 39 (atIndex a i + 80) :: readLog e 40 (a.query+80) ::
      quiet e 41 :: quiet e 42 :: readLog e 43 (atIndex a i + 88) :: readLog e 44 (a.query+88) ::
      quiet e 45 :: quiet e 46 :: readLog e 47 (atIndex a i + 96) :: readLog e 48 (a.query+96) ::
      quiet e 49 :: quiet e 50 :: readLog e 51 (atIndex a i + 104) :: readLog e 52 (a.query+104) ::
      quiet e 53 :: quiet e 54 :: readLog e 55 (atIndex a i + 112) :: readLog e 56 (a.query+112) ::
      quiet e 57 :: quiet e 58 :: quiet e 59 :: quiet e 60 ::
        (if hit m a i then finishLog e a else
          readLog e 61 (a.query+120) :: quiet e 62 :: quiet e 63 :: quiet e 64 :: scan e m a (i+1) n)) := by
  let x := addr (u64At m (atIndex a i+8))
  let y := addr (u64At m (a.query+8))
  let b := (put s 11 x).advancePC
  let c := (put b 12 y).advancePC
  let u := (put c 11 (x ^^^ y)).advancePC
  let v := (put u 10 (get s 10 ||| (x ^^^ y))).advancePC
  obtain ⟨first,B,_,ixB,rowB⟩ := readStep ha h 11 0 8 (atIndex a i+8) (by decide) (by decide) rfl
    (by rw [row,← BitVec.ofNat_add]) (by
      intro j hj
      apply Or.inl
      rw [show atIndex a i + 8 = a.table + (i*a.stride+8) from Nat.add_assoc ..]
      exact addr_within_sub he.tableFit (by have := fitAt he lt;omega : i*a.stride+8+8 ≤ a.count*a.stride) hj)
  obtain ⟨second,C,_,ixC,rowC⟩ := readStep ha (s:=b) B 12 1 8 (a.query+8) (by decide) (by decide) rfl
    (by rw [B.right,← BitVec.ofNat_add]) (fun _ hj => Or.inr (addr_within_sub he.queryFit (by decide : 8+8 ≤ 128) hj))
  have evalu : e.prog.evalInst stateDiff c = u := by
    have eq (s : State) : e.prog.evalInst stateDiff s =
        (put s 11 (get s 11 ^^^ get s 12)).advancePC := by
      simp [Program.evalInst,execInstWithSvc,shiftVal,shift64,evalLogical,State.readReg,State.writeReg]
    rw [eq]
    simp (config := {decide := true}) only [b,c,u,v,getNext,getPutOther,getPutSame]
    <;> rfl
  obtain ⟨stepu,U,valu,ixu,rowu⟩ := logicalStep ha (s := c) C 11 (x ^^^ y)
    (by decide) (by decide) stateDiff rfl evalu (Event.mk.injEq .. |>.mpr ⟨C.pc,h.sp,rfl,rfl⟩) rfl rfl
  have evalv : e.prog.evalInst combine u = v := by
    have eq (s : State) : e.prog.evalInst combine s =
        (put s 10 (get s 10 ||| get s 11)).advancePC := by
      simp [Program.evalInst,execInstWithSvc,shiftVal,shift64,evalLogical,State.readReg,State.writeReg]
    rw [eq]
    simp (config := {decide := true}) only [b,c,u,v,getNext,getPutOther,getPutSame]
    <;> rfl
  obtain ⟨stepv,V,valv,ixv,rowv⟩ := logicalStep ha (s := u) U 10 (get s 10 ||| (x ^^^ y))
    (by decide) (by decide) combine rfl evalv (Event.mk.injEq .. |>.mpr ⟨U.pc,h.sp,rfl,rfl⟩) rfl rfl
  change get v 10 = get s 10 ||| (x ^^^ y) at valv
  rw [tag] at valv
  obtain ⟨f,walk,post⟩ := compare24 he ha i n lt next v V
    (ixv.trans (ixu.trans (ixC.trans (ixB.trans ix)))) (rowv.trans (rowu.trans (rowC.trans (rowB.trans row)))) valv
  exact ⟨f,first _ _ (second _ _ (stepu _ _ (stepv _ _ walk))),post⟩

private theorem inspectRow {e : Env} {m : Lantern.Reference.Memory} {a : Args}
    (he : Entry m a) (ha : admitted e m a) (i n : Nat) (lt : i < a.count)
    (next : ∀ t, Ready e a 1 t → get t 9 = addr (i+1) → get t 0 = addr (atIndex a (i+1)) →
      Runs e m a t (search m a (i+1) n) (scan e m a (i+1) n))
    (s : State) (h : Ready e a 4 s) (ix : get s 9 = addr i) (row : get s 0 = addr (atIndex a i)) :
    Runs e m a s (search m a i (n+1))
      (readLog e 4 (atIndex a i) :: readLog e 5 a.query :: quiet e 6 :: readLog e 7 (atIndex a i + 8) :: readLog e 8 (a.query+8) ::
      quiet e 9 :: quiet e 10 :: readLog e 11 (atIndex a i + 24) :: readLog e 12 (a.query+24) ::
      quiet e 13 :: quiet e 14 :: readLog e 15 (atIndex a i + 32) :: readLog e 16 (a.query+32) ::
      quiet e 17 :: quiet e 18 :: readLog e 19 (atIndex a i + 40) :: readLog e 20 (a.query+40) ::
      quiet e 21 :: quiet e 22 :: readLog e 23 (atIndex a i + 48) :: readLog e 24 (a.query+48) ::
      quiet e 25 :: quiet e 26 :: readLog e 27 (atIndex a i + 56) :: readLog e 28 (a.query+56) ::
      quiet e 29 :: quiet e 30 :: readLog e 31 (atIndex a i + 64) :: readLog e 32 (a.query+64) ::
      quiet e 33 :: quiet e 34 :: readLog e 35 (atIndex a i + 72) :: readLog e 36 (a.query+72) ::
      quiet e 37 :: quiet e 38 :: readLog e 39 (atIndex a i + 80) :: readLog e 40 (a.query+80) ::
      quiet e 41 :: quiet e 42 :: readLog e 43 (atIndex a i + 88) :: readLog e 44 (a.query+88) ::
      quiet e 45 :: quiet e 46 :: readLog e 47 (atIndex a i + 96) :: readLog e 48 (a.query+96) ::
      quiet e 49 :: quiet e 50 :: readLog e 51 (atIndex a i + 104) :: readLog e 52 (a.query+104) ::
      quiet e 53 :: quiet e 54 :: readLog e 55 (atIndex a i + 112) :: readLog e 56 (a.query+112) ::
      quiet e 57 :: quiet e 58 :: quiet e 59 :: quiet e 60 ::
        (if hit m a i then finishLog e a else
          readLog e 61 (a.query+120) :: quiet e 62 :: quiet e 63 :: quiet e 64 :: scan e m a (i+1) n)) := by
  let x := addr (u64At m (atIndex a i))
  let y := addr (u64At m a.query)
  let b := (put s 10 x).advancePC
  let c := (put b 11 y).advancePC
  let d := (put c 10 (x ^^^ y)).advancePC
  obtain ⟨first,B,v,ixB,rowB⟩ := readStep ha h 10 0 0 (atIndex a i) (by decide) (by decide) rfl
    (by rw [row];exact BitVec.add_zero _) (fun _ hj => Or.inl (addr_within_sub he.tableFit (show i*a.stride+8 ≤ a.count*a.stride by have := fitAt he lt; omega) hj))
  obtain ⟨second,C,w,ixC,rowC⟩ := readStep ha (s := b) B 11 1 0 a.query (by decide) (by decide) rfl
    (by rw [B.right];exact BitVec.add_zero _) (fun _ hj => Or.inr (addr_within_sub he.queryFit (by decide : 0+8 ≤ 128) hj))
  have evalD : e.prog.evalInst tagDiff c = d := by
    have eq (s : State) : e.prog.evalInst tagDiff s =
        (put s 10 (get s 10 ^^^ get s 11)).advancePC := by
      simp [Program.evalInst,execInstWithSvc,shiftVal,shift64,evalLogical,State.readReg,State.writeReg]
    rw [eq]
    simp (config := {decide := true}) only [b,c,d,getNext,getPutOther,getPutSame]
    <;> rfl
  obtain ⟨stepD,D,valD,ixD,rowD⟩ := logicalStep ha (s := c) C 10 (x ^^^ y)
    (by decide) (by decide) tagDiff rfl evalD (Event.mk.injEq .. |>.mpr ⟨C.pc,h.sp,rfl,rfl⟩) rfl rfl
  obtain ⟨f,walk,post⟩ := compare8 he ha i n lt next d D
    (ixD.trans (ixC.trans (ixB.trans ix))) (rowD.trans (rowC.trans (rowB.trans row))) valD
  exact ⟨f,first _ _ (second _ _ (stepD _ _ walk)),post⟩

private theorem loop {e : Env} {m : Lantern.Reference.Memory} {a : Args}
    (he : Entry m a) (ha : admitted e m a) (n i : Nat) (total : i+n = a.count)
    (s : State) (h : Ready e a 1 s) (ix : get s 9 = addr i) (row : get s 0 = addr (atIndex a i)) :
    Runs e m a s (search m a i n) (scan e m a i n) := by
  induction n generalizing i s with
  | _ =>
    let x := addr i
    let y := addr (u64At m (a.query+16))
    let b := (put s 10 y).advancePC
    let t := (b.setPState (AddWithCarry64 x (~~~y) true).2).advancePC
    obtain ⟨first,B,v,ixB,rowB⟩ := readStep ha h 10 1 16 (a.query+16) (by decide) (by decide) rfl
      (by rw [h.right,← BitVec.ofNat_add]) (fun _ hj => Or.inr (addr_within_sub he.queryFit (by decide : 16+8 ≤ 128) hj))
    have cmp : e.prog.evalInst (regOp .SUBS .xzr (r 9) (r 10)) b = t := by
      rw [cmpStep]
      simp (config := {decide := true}) only [t,b,getNext,getPutOther,getPutSame,ix,x]
    have pt : t.pc = pcAt e 3 := advancePcAt (s := b.setPState _) B.pc
    have loaded : e.prog.CodeLoaded s.mem := h.mem.symm ▸ ha.2.loaded
    have second : Fragment e b t (quiet e 2) :=
      one (s := b) (i := ⟨2,by decide⟩) ha.1 loaded h.running B.pc rfl rfl cmp
        (Event.mk.injEq .. |>.mpr ⟨B.pc,h.sp,rfl,rfl⟩)
    have third : Fragment e t (e.prog.evalInst (.bCond .CS 248) t) (quiet e 3) :=
      one (s := t) (i := ⟨3,by decide⟩) ha.1 loaded h.running pt rfl rfl rfl
        (Event.mk.injEq .. |>.mpr ⟨pt,h.sp,rfl,rfl⟩)
    have branch : e.prog.evalInst (.bCond .CS 248) t =
        if i < a.count then t.advancePC else t.setPC (t.pc+248) := by
      change (if (AddWithCarry64 x (~~~y) true).2.c then t.setPC (t.pc+248) else t.advancePC) = _
      have bound := countBound he
      have xx : x.toNat = i := Nat.mod_eq_of_lt (by omega)
      have yy : y.toNat = a.count := (CommitteeFind.word _ _).trans he.countEq
      rw [subC]
      simp only [decide_eq_true_eq,xx,yy,← Nat.not_lt,ite_not]
    rw [branch] at third
    rw [scan]
    first
    | (have no : ¬i < a.count := by omega
       rw [ite_eq_right no] at third
       have T : Ready e a 65 (t.setPC (t.pc+248)) :=
         ⟨pcForward pt 248 (by decide),h.running,h.mem,h.sp,h.fp,B.right,B.out,B.saved⟩
       obtain ⟨f,walk,post⟩ := miss he ha _ T
       exact ⟨f,first _ _ (second _ _ (third _ _ walk)),post⟩)
    | (rename_i k ih
       have lt : i < a.count := by omega
       rw [ite_eq_left lt] at third
       have T : Ready e a 4 t.advancePC :=
         ⟨advancePcAt pt,h.running,h.mem,h.sp,h.fp,B.right,B.out,B.saved⟩
       obtain ⟨f,walk,post⟩ := inspectRow he ha i k lt (ih (i+1) (by omega)) _ T
         (ixB.trans ix) (rowB.trans row)
       exact ⟨f,first _ _ (second _ _ (third _ _ walk)),post⟩)

def footprint (e : Env) (m : Lantern.Reference.Memory) (a : Args) :=
  quiet e 0 :: scan e m a 0 a.count


theorem execution (e : Env) (m : Lantern.Reference.Memory) (a : Args)
    (he : Entry m a) (ha : admitted e m a) :
    Runs e m a e.state (ref m a) (footprint e m a) := by
  let s := (put e.state 9 0).advancePC
  have pc : e.state.pc = pcAt e 0 := by simpa [pcAt,ha.1.offset] using ha.2.pc
  have first : Fragment e e.state s (quiet e 0) :=
    one (s := e.state) (i := ⟨0,by decide⟩) ha.1 ha.2.loaded ha.2.running pc rfl rfl
      (movZStep e.prog e.state 9 0) (Event.mk.injEq .. |>.mpr ⟨pc,rfl,rfl,rfl⟩)
  have ready : Ready e a 1 s := by
    refine ⟨advancePcAt (s := put e.state 9 0) pc,ha.2.running,rfl,rfl,rfl,?_,?_,?_⟩
    · simp only [s,getNext,getPutOther _ _ _ _ (by decide : (1#5) ≠ 9#5)]
      exact ha.2.argRegs 1 (by simp [argsList])
    · simp only [s,getNext,getPutOther _ _ _ _ (by decide : (2#5) ≠ 9#5)]
      exact ha.2.argRegs 2 (by simp [argsList])
    · intro j lo up
      simp only [s,getNext,getPutOther _ _ _ _ (apartReg lo up (by decide : 9 < 18))]
  obtain ⟨f,walk,post⟩ := loop he ha a.count 0 (Nat.zero_add _) s ready
    (by simp only [s,getNext,getPutSame _ 9 _ (by decide)]; rfl)
    (by simp (config := {decide := true}) only [s,getNext,getPutOther]; simp only [atIndex,Nat.zero_mul,Nat.add_zero]; exact ha.2.argRegs 0 (by simp [argsList]))
  rw [ref_eq]
  exact ⟨f,first _ _ walk,post⟩

private structure Safe (e : Env) (a : Args) (l : List Event) (fuel : Nat) : Prop where
  sp : ∀ ev ∈ l, ev.low = e.state.sp
  silent : calls e l = []
  accesses : ∀ x ∈ l.flatMap Event.accesses,
    x = ⟨true, addr a.out, 8⟩ ∨ (∃ d, d+8 ≤ a.count*a.stride ∧ x = ⟨false,addr (a.table+d),8⟩) ∨
      ∃ d, d+8 ≤ 128 ∧ x = ⟨false,addr (a.query+d),8⟩
  steps : l.length ≤ fuel

private theorem Safe.add {e : Env} {a : Args} {l : List Event} {fuel : Nat}
    (h : Safe e a l fuel) (i : Nat) (xs : List DataAccess)
    (ok : ∀ x ∈ xs, x = ⟨true, addr a.out, 8⟩ ∨ (∃ d, d+8 ≤ a.count*a.stride ∧ x = ⟨false,addr (a.table+d),8⟩) ∨
      ∃ d, d+8 ≤ 128 ∧ x = ⟨false,addr (a.query+d),8⟩) :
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
    (h : Safe e a l fuel) (i d : Nat) (ok : d+8 ≤ 128) :
    Safe e a (readLog e i (a.query+d) :: l) (fuel+1) :=
  h.add i _ (fun _ hx => Or.inr (Or.inr ⟨d,ok,List.mem_singleton.mp hx⟩))

private theorem Safe.row {e : Env} {a : Args} {l : List Event} {fuel : Nat}
    (h : Safe e a l fuel) (i d : Nat) (ok : d+8 ≤ a.count*a.stride) :
    Safe e a (readLog e i (a.table+d) :: l) (fuel+1) :=
  h.add i _ (fun _ hx => Or.inr (Or.inl ⟨d,ok,List.mem_singleton.mp hx⟩))

private theorem safeFinish (e : Env) (a : Args) :
    Safe e a (finishLog e a) 3 := by
  have nil : Safe e a [] 0 := ⟨by simp,rfl,by simp,by simp⟩
  have tail := (nil.skip 68).skip 67
  exact tail.add 66 [⟨true,addr a.out,8⟩] (by simp)

private theorem safe (e : Env) (m : Lantern.Reference.Memory) (a : Args)
    (he : Entry m a) (d k : Nat) (fit : d+k ≤ a.count) :
    Safe e a (scan e m a d k) (64*k+7) := by
  induction k generalizing d with
  | zero =>
    rw [scan]
    exact ((((safeFinish e a).skip 65).skip 3).skip 2).query 1 16 (by decide)
  | succ k ih =>
    have tail := ih (d+1) (by omega)
    have extend {l : List Event} {fuel : Nat} (h : Safe e a l fuel) :=
      (((((((((((((((((((((((((((((((((((((((((((((((((((((((((((h.skip 60).skip 59).skip 58).skip 57).query 56 112 (by decide)).row 55 (d*a.stride+112)
        (by have := fitAt he (by omega : d < a.count); omega)).skip 54).skip 53).query 52 104 (by decide)).row 51 (d*a.stride+104)
        (by have := fitAt he (by omega : d < a.count); omega)).skip 50).skip 49).query 48 96 (by decide)).row 47 (d*a.stride+96)
        (by have := fitAt he (by omega : d < a.count); omega)).skip 46).skip 45).query 44 88 (by decide)).row 43 (d*a.stride+88)
        (by have := fitAt he (by omega : d < a.count); omega)).skip 42).skip 41).query 40 80 (by decide)).row 39 (d*a.stride+80)
        (by have := fitAt he (by omega : d < a.count); omega)).skip 38).skip 37).query 36 72 (by decide)).row 35 (d*a.stride+72)
        (by have := fitAt he (by omega : d < a.count); omega)).skip 34).skip 33).query 32 64 (by decide)).row 31 (d*a.stride+64)
        (by have := fitAt he (by omega : d < a.count); omega)).skip 30).skip 29).query 28 56 (by decide)).row 27 (d*a.stride+56)
        (by have := fitAt he (by omega : d < a.count); omega)).skip 26).skip 25).query 24 48 (by decide)).row 23 (d*a.stride+48)
        (by have := fitAt he (by omega : d < a.count); omega)).skip 22).skip 21).query 20 40 (by decide)).row 19 (d*a.stride+40)
        (by have := fitAt he (by omega : d < a.count); omega)).skip 18).skip 17).query 16 32 (by decide)).row 15 (d*a.stride+32)
        (by have := fitAt he (by omega : d < a.count); omega)).skip 14).skip 13).query 12 24 (by decide)).row 11 (d*a.stride+24)
        (by have := fitAt he (by omega : d < a.count); omega)).skip 10).skip 9).query 8 8 (by decide)).row 7 (d*a.stride+8)
        (by have := fitAt he (by omega : d < a.count); omega)).skip 6).query 5 0 (by decide)).row 4 (d*a.stride+0)
        (by have := fitAt he (by omega : d < a.count); omega)).skip 3).skip 2).query 1 16 (by decide)
    rw [scan]
    split
    · rw [show atIndex a d+8 = a.table + (d*a.stride+8) from Nat.add_assoc ..,
          show atIndex a d+24 = a.table + (d*a.stride+24) from Nat.add_assoc ..,
          show atIndex a d+32 = a.table + (d*a.stride+32) from Nat.add_assoc ..,
          show atIndex a d+40 = a.table + (d*a.stride+40) from Nat.add_assoc ..,
          show atIndex a d+48 = a.table + (d*a.stride+48) from Nat.add_assoc ..,
          show atIndex a d+56 = a.table + (d*a.stride+56) from Nat.add_assoc ..,
          show atIndex a d+64 = a.table + (d*a.stride+64) from Nat.add_assoc ..,
          show atIndex a d+72 = a.table + (d*a.stride+72) from Nat.add_assoc ..,
          show atIndex a d+80 = a.table + (d*a.stride+80) from Nat.add_assoc ..,
          show atIndex a d+88 = a.table + (d*a.stride+88) from Nat.add_assoc ..,
          show atIndex a d+96 = a.table + (d*a.stride+96) from Nat.add_assoc ..,
          show atIndex a d+104 = a.table + (d*a.stride+104) from Nat.add_assoc ..,
          show atIndex a d+112 = a.table + (d*a.stride+112) from Nat.add_assoc ..]
      have done := extend (safeFinish e a)
      exact ⟨done.sp,done.silent,done.accesses,Nat.le_trans done.steps (by omega)⟩
    · rw [show atIndex a d+8 = a.table + (d*a.stride+8) from Nat.add_assoc ..,
          show atIndex a d+24 = a.table + (d*a.stride+24) from Nat.add_assoc ..,
          show atIndex a d+32 = a.table + (d*a.stride+32) from Nat.add_assoc ..,
          show atIndex a d+40 = a.table + (d*a.stride+40) from Nat.add_assoc ..,
          show atIndex a d+48 = a.table + (d*a.stride+48) from Nat.add_assoc ..,
          show atIndex a d+56 = a.table + (d*a.stride+56) from Nat.add_assoc ..,
          show atIndex a d+64 = a.table + (d*a.stride+64) from Nat.add_assoc ..,
          show atIndex a d+72 = a.table + (d*a.stride+72) from Nat.add_assoc ..,
          show atIndex a d+80 = a.table + (d*a.stride+80) from Nat.add_assoc ..,
          show atIndex a d+88 = a.table + (d*a.stride+88) from Nat.add_assoc ..,
          show atIndex a d+96 = a.table + (d*a.stride+96) from Nat.add_assoc ..,
          show atIndex a d+104 = a.table + (d*a.stride+104) from Nat.add_assoc ..,
          show atIndex a d+112 = a.table + (d*a.stride+112) from Nat.add_assoc ..]
      rw [show 64*(k+1)+7 = 64*k+7+64 by omega]
      exact extend ((((tail.skip 64).skip 63).skip 62).query 61 120 (by decide))

private theorem safety (e : Env) (m : Lantern.Reference.Memory) (a : Args) (he : Entry m a) :
    Safe e a (footprint e m a) (stepBound m a) :=
  (safe e m a he 0 a.count (by omega)).skip 0

private theorem access {e : Env} {m : Lantern.Reference.Memory} {a : Args} (he : Entry m a)
    {l : List Event} (hs : Safe e a l (stepBound m a))
    (w : Bool) (q : Lantern.Reference.Address) (h : q ∈ dataBytes e w l) :
    if w then contract.writable m a q else contract.readable m a q := by
  obtain ⟨x,hx,hq⟩ := List.mem_flatMap.mp (List.mem_filter.mp h).1
  obtain ⟨hx,hw⟩ := List.mem_filter.mp hx
  rw [← beq_iff_eq.mp hw]
  obtain ⟨j,hj,rfl⟩ := List.mem_map.mp hq
  rcases hs.accesses _ hx with rfl | ⟨d,hd,rfl⟩ | ⟨d,hd,rfl⟩
  · exact addr_within_sub he.outFits (by decide : 0 + 8 ≤ 8) (List.mem_range.mp hj)
  · exact Or.inl (addr_within_sub he.tableFit hd (List.mem_range.mp hj))
  · exact Or.inr (addr_within_sub he.queryFit hd (List.mem_range.mp hj))

/-- The lookup writes just the result word, preserving the caller's mappings. -/
theorem resume {e : Env} {m : Lantern.Reference.Memory} {a : Args}
    {f : State} {evs : List Event} (he : Entry m a) (ha : admitted e m a)
    (walk : DWalk e.prog e.mkEvent 0 e.state f evs) :
    (∀ p, f.mem.perm p = e.state.mem.perm p) ∧
    (∀ p, e.state.mem.isLazyFree p = false → f.mem.isLazyFree p = false) := by
  obtain ⟨_,hw,_,_,_,_,mem⟩ := execution e m a he ha
  obtain ⟨rfl,_⟩ := DWalk.unique hw walk
  rw [mem]
  exact ⟨fun _ => perm_write64 ..,fun _ h => isLazyFree_write64_false _ _ _ _ h⟩

theorem equal : spec.Equal .arm64 stepBound machine := by
  intro e m a he ha
  have hs := safety e m a he
  have runOK := execution e m a he ha
  generalize footprint e m a = l at hs runOK
  obtain ⟨t,walk,retOk,status,out,frame,_⟩ := runOK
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


theorem sameFootprintAt {e₁ e₂ : Env} {m₁ m₂ : Lantern.Reference.Memory} {a : Args}
    (base : e₁.base = e₂.base) (sp : e₁.state.sp = e₂.state.sp)
    (agree : ∀ i, i < a.count → (hit m₁ a i ↔ hit m₂ a i)) :
    footprint e₁ m₁ a = footprint e₂ m₂ a := by
  have aux (k d : Nat) (fit : d+k ≤ a.count) :
      scan e₁ m₁ a d k = scan e₂ m₂ a d k := by
    induction k generalizing d with
    | zero => simp [scan,readLog,quiet,finishLog,pcAt,base,sp]
    | succ k ih =>
      have same := ih (d+1) (by omega)
      have eq := agree d (by omega)
      simp only [scan,readLog,quiet,finishLog,pcAt,base,sp,eq,same]
  have all := aux a.count 0 (by omega)
  simp only [footprint,all,quiet,pcAt,base,sp]

private theorem sameLog {e₁ e₂ : Env} {m₁ m₂ : Lantern.Reference.Memory} {a : Args}
    (he : Entry m₁ a) (hp : SamePublic e₁ e₂)
    (hm : ∀ p, contract.readable m₁ a p → ¬contract.secret m₁ a p → m₁ p = m₂ p) :
    footprint e₁ m₁ a = footprint e₂ m₂ a := by

  have agree (i : Nat) (lt : i < a.count) : hit m₁ a i ↔ hit m₂ a i := by
    have fields (p n d : Nat) (ok : d+8 ≤ n) (fit : Fits p n)
        (region : ∀ q, Within p n q → contract.readable m₁ a q) :
        u64At m₁ (p+d) = u64At m₂ (p+d) := by
      apply GetMaxPayloadGasLimit.u64At_congr
      intro j hj
      apply hm _ _ (fun h => h)
      rw [show addr (p+d+j) = addr (p+d) + addr j from BitVec.ofNat_add ..]
      exact region _ (addr_within_sub fit ok hj)
    have col (d : Nat) (ok : d+8 ≤ 120) :
        u64At m₁ (atIndex a i+d) = u64At m₂ (atIndex a i+d) := by
      unfold atIndex
      rw [Nat.add_assoc]
      exact fields a.table _ (i*a.stride+d) (by have := fitAt he lt;omega) he.tableFit (fun _ h => Or.inl h)
    have key (d : Nat) (ok : d+8 ≤ 128) := fields a.query _ d ok he.queryFit (fun _ h => Or.inr h)
    unfold hit
    rw [col 8 (by decide),
        col 24 (by decide),
        col 32 (by decide),
        col 40 (by decide),
        col 48 (by decide),
        col 56 (by decide),
        col 64 (by decide),
        col 72 (by decide),
        col 80 (by decide),
        col 88 (by decide),
        col 96 (by decide),
        col 104 (by decide),
        col 112 (by decide),
        key 8 (by decide),
        key 24 (by decide),
        key 32 (by decide),
        key 40 (by decide),
        key 48 (by decide),
        key 56 (by decide),
        key 64 (by decide),
        key 72 (by decide),
        key 80 (by decide),
        key 88 (by decide),
        key 96 (by decide),
        key 104 (by decide),
        key 112 (by decide)]
    have r0 := col 0 (by decide)
    have k0 := key 0 (by decide)
    simp only [Nat.add_zero] at r0 k0
    rw [r0,k0]
  exact sameFootprintAt hp.1 hp.2.2.2.2.2.1 agree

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

abbrev ControlTrace := Lantern.Reference.CommitteeFind.ControlTrace machine controlExecution

theorem controlTrace : ControlTrace := by
  intro e₁ e₂ m₁ m₂ a f₁ f₂ pcs₁ pcs₂ he₁ he₂ ha₁ ha₂ hp hm ex₁ ex₂
  obtain ⟨_, hw₁, _⟩ := execution e₁ m₁ a he₁ ha₁
  obtain ⟨_, hw₂, _⟩ := execution e₂ m₂ a he₂ ha₂
  obtain ⟨t₁, hx₁, rfl⟩ := ex₁
  obtain ⟨t₂, hx₂, rfl⟩ := ex₂
  rw [(DWalk.unique hx₁ hw₁).2, (DWalk.unique hx₂ hw₂).2]
  exact congrArg (List.map Event.pc) (sameLog he₁ hp hm)

private def sampleArgs : Args := ⟨.mainnet, 0x2000038, 0x2010000, 0x2100000, 0, 0⟩
private def sampleBase : Lantern.Reference.Address := 0x37b040
private def sampleProg : Program := .ofWords sampleBase (words).toList
private def sampleData (q : Lantern.Reference.Address) : BitVec 8 :=
  if q.toNat = 0x2010000 then 1 else 0
private def sampleMem : Arm64.Memory := {
  cells := fun p => if sampleBase.toNat ≤ p.toNat ∧ p.toNat < sampleBase.toNat + 276 then
    some (some Perm.rx, (sampleProg).code[(p - sampleBase).toNat]!)
    else some (some Perm.rw, sampleData p)
}
private def sampleEnv : Env := {
  state := {
    pc := sampleBase
    sp := 0x3000000
    regs := ((RegFile.empty.write 0 (addr sampleArgs.table)).write 1 (addr sampleArgs.query)).write 2 (addr sampleArgs.out)
    mem := (sampleMem)
    status := .Running
  }
  prog := (sampleProg)
  base := sampleBase
  textBytes := 276
  calleeName := fun _ => ""
  mkEvent := event
  stackBytes := 0
  entryOffset := 0
}

private theorem sampleLoaded : (sampleProg).CodeLoaded (sampleMem) := by
  unfold Program.CodeLoaded
  refine ⟨by decide, by decide, ?_⟩
  intro i hi
  change i < 276 at hi
  have hp : (sampleBase + addr i).toNat = 0x37b040 + i := by
    rw [BitVec.toNat_add, BitVec.toNat_ofNat, show sampleBase.toNat = 0x37b040 from rfl,
      Nat.mod_eq_of_lt (by omega : i < 2 ^ 64), Nat.mod_eq_of_lt (by omega)]
  have hi' : (sampleBase + addr i - sampleBase).toNat = i := by
    rw [show sampleBase + addr i - sampleBase = addr i by bv_omega]
    rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]
  have hc : (sampleMem).cells (sampleBase + addr i) = some (some Perm.rx, (sampleProg).code[i]) := by
    simp only [sampleMem, hp, show sampleBase.toNat = 0x37b040 from rfl, hi']
    rw [ite_eq_left (by omega : 0x37b040 ≤ 0x37b040 + i ∧ 0x37b040 + i < 0x37b040 + 276),
      getElem!_pos (sampleProg).code i hi]
  change (sampleMem).read8 (sampleBase + addr i) = _ ∧ (sampleMem).perm (sampleBase + addr i) = some Perm.rx ∧
    (sampleMem).isLazyFree (sampleBase + addr i) = false
  simp [Arm64.Memory.read8, Arm64.Memory.perm, Arm64.Memory.isLazyFree, hc] <;> exact ⟨rfl, rfl⟩

private theorem samplePerm (q : Lantern.Reference.Address) (hq : 0x37b040 + 276 ≤ q.toNat) :
    (sampleMem).canRead q 1 = true ∧ (sampleMem).canWrite q 1 = true := by
  have hc : (sampleMem).cells q = some (some Perm.rw, sampleData q) := by
    change (if 0x37b040 ≤ q.toNat ∧ q.toNat < 0x37b040 + 276 then _ else _) = _
    rw [ite_eq_right (by omega : ¬(0x37b040 ≤ q.toNat ∧ q.toNat < 0x37b040 + 276))]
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
      | 0 | 1 | 2 => rfl
      | _ + 3 => change _ < 3 at hi; omega
    · intro q hq
      change 0x3000000 - 0 ≤ q.toNat ∧ q.toNat < 0x3000000 at hq
      omega
    · intro q hq h
      change 0x2100000 ≤ q.toNat ∧ q.toNat < 0x2100000 + 8 at hq
      change 0x37b040 ≤ q.toNat ∧ q.toNat < 0x37b040 + 276 at h
      omega
    · intro q hq
      change 0x3000000 - 0 ≤ q.toNat ∧ q.toNat < 0x3000000 at hq
      omega
    · intro q hq
      change (0x2000038 ≤ q.toNat ∧ q.toNat < 0x2000038 + 0) ∨
        (0x2010000 ≤ q.toNat ∧ q.toNat < 0x2010000 + 128) at hq
      exact ((samplePerm) q (by omega)).1
    · intro q hq
      change 0x2100000 ≤ q.toNat ∧ q.toNat < 0x2100000 + 8 at hq
      exact (samplePerm) q (by omega)


end Lantern.ARM64.CommitteeFind
