import LanternReference.GetMaxPayloadGasLimit
import LanternReference.FindNode
import LanternModels.ARM64.lantern_find_nodeImage
import LanternProofs.ARM64.lantern_app_store_slot.Loop

namespace Lantern.ARM64.FindNode

open Arm64 Lantern.Contract Lantern.Models Lantern.Models.ARM64
open Lantern.Reference Lantern.Reference.FindNode
open Lantern.Proofs.ARM64.Contract Lantern.Proofs.ARM64.Helpers Lantern.Proofs.ARM64.Helpers.Mem
open Lantern.Proofs.ARM64.lantern_app_store_slot
  (r get put load movZ regOp retInst event loadStep movZStep immOp subResult cmpStep subC subZ addRegStep subRegStep retStep
    getPutSame getPutOther getNext getPc pcAt advancePcAt pcForward)

set_option linter.unusedSimpArgs false
set_option maxHeartbeats 2400000
set_option maxRecDepth 6144

private abbrev contract := spec



abbrev stepBound (_ : Lantern.Reference.Memory) (a : Args) : Nat := 24*a.count+10

abbrev words := lantern_find_node.words0


private abbrev field (dst base : Nat) (off : BitVec 64) : Instr :=
  .ldr .W64 .X64 false (r dst) (.Offset (r base) off)
private abbrev absent : Instr := .moveWide .W64 .MOVN (r 9) 0 0
private def publish : Instr := .str .X64 (r 9) (.Offset (r 2) 0)

private abbrev tagDiff : Instr := .logicalShift .W64 .EOR (r 10) (r 10) (r 11) .LSL 0
private abbrev stateDiff : Instr := .logicalShift .W64 .EOR (r 11) (r 11) (r 12) .LSL 0
private abbrev combine : Instr := .logicalShift .W64 .ORR (r 10) (r 10) (r 11) .LSL 0

def instrs : Array Instr :=
  #[field 10 1 48, regOp .ADD (r 0) (r 0) (r 10), movZ 9 0, field 10 1 32, regOp .SUBS .xzr (r 9) (r 10), .bCond .CS 88,
    field 10 0 0, field 11 1 0, tagDiff, field 11 0 8, field 12 1 8, stateDiff, combine,
    field 11 0 16, field 12 1 16, stateDiff, combine,
    field 11 0 24, field 12 1 24, stateDiff, combine, regOp .SUBS .xzr (r 10) .xzr, .bCond .EQ 24,
    field 10 1 40, regOp .ADD (r 0) (r 0) (r 10), immOp .ADD 9 9 1, .b (-92),
    absent, publish, movZ 0 0, retInst]

theorem decoded (i : Fin 31) : decode (words)[i.val]! = some (instrs)[i.val]! := by decide +revert

def program (e : Env) : Program := .ofWords e.base (words).toList

structure Image (e : Env) : Prop where
  offset : e.entryOffset = 0
  size : e.textBytes = 124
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
    (placed : e.prog.CodeLoaded s.mem) {i : Fin 31} (pc : s.pc = pcAt e i.val) :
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
  have hsize : e.prog.code.length = 124 := by
    rw [h.prog, program, ofWords_code_length]
    decide
  have hbase : e.prog.base = e.base := by rw [h.prog, program]; rfl
  have hout : ¬Within out 8 (e.prog.base + addr i) := fun hw => by
    apply apart _ hw
    rw [hbase, hsize] at hfit
    have hi' : i < 124 := hsize ▸ hi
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

private theorem one {e : Env} {s t : State} {ev : Event} {i : Fin 31}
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
  [⟨pcAt e 28,e.state.sp,[⟨true,addr a.out,8⟩],none⟩, quiet e 29, quiet e 30]

private def Runs (e : Env) (m : Lantern.Reference.Memory) (a : Args) (s : State)
    (n : Nat) (log : List Event) : Prop :=
  ∃ f, DWalk e.prog e.mkEvent 0 s f log ∧ machine.returned e f ∧
    (get f 0).toNat = Status.OK ∧ HoldsU64 f.mem.read8 a.out n ∧
    (∀ p, ¬contract.writable m a p → f.mem.read8 p = m p)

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
    (he : Entry m a) (ha : admitted e m a) (b : State) (h : Ready e a 28 b)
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
  have pc : c.pc = pcAt e 29 :=
    advancePcAt (s := b.setMem (e.state.mem.write64 (addr a.out) val)) pb
  have pd : d.pc = pcAt e 30 := advancePcAt (s := put c 0 0) pc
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
  have hit := fetch (s := d) (i := ⟨30,by decide⟩) ha.1 loaded' pd
  change _ = some retInst at hit
  have done := DWalk.last (s := d) (prog := e.prog) (mkEv := e.mkEvent) h.running
    hit (by rfl) (by rw [last]; exact h.running)
  have obs : e.mkEvent retInst d = quiet e 30 := by
    rw [ha.1.mkEvent]
    exact Event.mk.injEq .. |>.mpr ⟨pd,h.sp,rfl,rfl⟩
  rw [last,obs] at done

  have second : Fragment e b c ⟨pcAt e 28,e.state.sp,[⟨true,addr a.out,8⟩],none⟩ := by
    apply one (s := b) (i := ⟨28,by decide⟩) ha.1 loaded h.running pb rfl rfl store
    exact Event.mk.injEq .. |>.mpr ⟨pb,h.sp,congrArg (fun p => [DataAccess.mk true p 8])
        ((BitVec.add_zero (get b 2)).trans out),rfl⟩
  have third : Fragment e c d (quiet e 29) :=
    one (s := c) (i := ⟨29,by decide⟩) ha.1 loaded' h.running pc rfl rfl
      (movZStep e.prog c 0 0) (Event.mk.injEq .. |>.mpr ⟨pc,h.sp,rfl,rfl⟩)
  refine ⟨f,second _ _ (third _ _ done),⟨⟨rfl,h.sp,?_,?_⟩,h.fp⟩,?_,?_,?_⟩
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
  | _, 0 => readLog e 3 (a.query+32) :: quiet e 4 :: quiet e 5 :: quiet e 27 :: finishLog e a
  | i, n+1 =>
    readLog e 3 (a.query+32) :: quiet e 4 :: quiet e 5 ::
    readLog e 6 (atIndex a i) :: readLog e 7 a.query :: quiet e 8 :: readLog e 9 (atIndex a i + 8) :: readLog e 10 (a.query+8) ::
      quiet e 11 :: quiet e 12 :: readLog e 13 (atIndex a i + 16) :: readLog e 14 (a.query+16) ::
      quiet e 15 :: quiet e 16 :: readLog e 17 (atIndex a i + 24) :: readLog e 18 (a.query+24) ::
      quiet e 19 :: quiet e 20 :: quiet e 21 :: quiet e 22 ::
      (if hit m a i then finishLog e a else
        readLog e 23 (a.query+40) :: quiet e 24 :: quiet e 25 :: quiet e 26 :: scan e m a (i+1) n)

private theorem readStep {e : Env} {m : Lantern.Reference.Memory} {a : Args}
    (ha : admitted e m a) {s : State} {i : Nat} (h : Ready e a i s)
    (dst base off p : Nat) (small : dst = 10 ∨ dst = 11 ∨ dst = 12)
    (hi : i < 31) (op : instrs[i]! = field dst base (addr off))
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
    (hi : i < 31) (op : Instr) (hw : instrs[i]! = op)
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
    (he : Entry m a) (ha : admitted e m a) (s : State) (h : Ready e a 27 s) :
    Runs e m a s missing (quiet e 27 :: finishLog e a) := by
  let b := (put s 9 (addr missing)).advancePC
  have op : e.prog.evalInst absent s = b := by rfl
  have first : Fragment e s b (quiet e 27) :=
    one (i := ⟨27,by decide⟩) ha.1 (h.mem.symm ▸ ha.2.loaded) h.running h.pc rfl rfl op
      (Event.mk.injEq .. |>.mpr ⟨h.pc,h.sp,rfl,rfl⟩)
  have B : Ready e a 28 b := by
    refine ⟨advancePcAt (s := put s 9 _) h.pc,h.running,h.mem,h.sp,h.fp,?_,?_,?_⟩
    · simp (config := {decide := true}) only [b,getNext,getPutOther,h.right]
    · simp (config := {decide := true}) only [b,getNext,getPutOther,h.out]
    · intro j lo up
      simp only [b,getNext,getPutOther _ _ _ _ (apartReg lo up (by decide : 9 < 18)),h.saved j lo up]
  obtain ⟨f,walk,post⟩ := finish he ha b B missing (by decide)
    (by simp only [b,getNext,getPutSame _ 9 _ (by decide)])
  exact ⟨f,first _ _ walk,post⟩

private theorem advance {e : Env} {m : Lantern.Reference.Memory} {a : Args}
    (he : Entry m a) (ha : admitted e m a) (i n : Nat) (lt : i < a.count)
    (next : ∀ t, Ready e a 3 t → get t 9 = addr (i+1) → get t 0 = addr (atIndex a (i+1)) →
      Runs e m a t (search m a (i+1) n) (scan e m a (i+1) n))
    (s : State) (h : Ready e a 23 s) (ix : get s 9 = addr i) (row : get s 0 = addr (atIndex a i)) :
    Runs e m a s (search m a (i+1) n)
      (readLog e 23 (a.query+40) :: quiet e 24 :: quiet e 25 :: quiet e 26 :: scan e m a (i+1) n) := by
  let b := (put s 10 (addr (u64At m (a.query+40)))).advancePC
  obtain ⟨first,B,v,ixB,rowB⟩ := readStep ha h 10 1 40 (a.query+40) (by decide) (by decide) rfl
    (by rw [h.right,← BitVec.ofNat_add]) (fun _ hj => Or.inr (addr_within_sub he.queryFit (by decide : 40+8 ≤ 56) hj))
  let c := (put b 0 (addr (atIndex a (i+1)))).advancePC
  let d := (put c 9 (addr (i+1))).advancePC
  let t := d.setPC (d.pc + (-92))
  have add : e.prog.evalInst (regOp .ADD (r 0) (r 0) (r 10)) b = c := by
    change get b 0 = _ at rowB
    change get b 10 = _ at v
    rw [addRegStep,rowB,row,v,he.strideEq,nextIndex a lt]
  have inc : e.prog.evalInst (immOp .ADD 9 9 1) c = d := by
    have x : get c 9 = addr i := by
      simp only [c,getNext,getPutOther _ _ _ _ (by decide : 9#5 ≠ 0#5)]
      exact ixB.trans ix
    rw [bump,x,show addr i + 1 = addr (i+1) from (BitVec.ofNat_add ..).symm]
  have pc : c.pc = pcAt e 25 := advancePcAt (s := put b 0 _) B.pc
  have pd : d.pc = pcAt e 26 := advancePcAt (s := put c 9 _) pc
  have loaded : e.prog.CodeLoaded s.mem := h.mem.symm ▸ ha.2.loaded
  have second : Fragment e b c (quiet e 24) :=
    one (s := b) (i := ⟨24,by decide⟩) ha.1 loaded h.running B.pc rfl rfl add
      (Event.mk.injEq .. |>.mpr ⟨B.pc,h.sp,rfl,rfl⟩)
  have third : Fragment e c d (quiet e 25) :=
    one (s := c) (i := ⟨25,by decide⟩) ha.1 loaded h.running pc rfl rfl inc
      (Event.mk.injEq .. |>.mpr ⟨pc,h.sp,rfl,rfl⟩)
  have fourth : Fragment e d t (quiet e 26) :=
    one (s := d) (t := t) (i := ⟨26,by decide⟩) ha.1 loaded h.running pd rfl rfl rfl
      (Event.mk.injEq .. |>.mpr ⟨pd,h.sp,rfl,rfl⟩)
  have T : Ready e a 3 t := by
    refine ⟨pcForward pd (-92) (by decide),h.running,h.mem,h.sp,h.fp,?_,?_,?_⟩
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
    (next : ∀ t, Ready e a 3 t → get t 9 = addr (i+1) → get t 0 = addr (atIndex a (i+1)) →
      Runs e m a t (search m a (i+1) n) (scan e m a (i+1) n))
    (v₃ : State) (h : Ready e a 21 v₃) (ix : get v₃ 9 = addr i)
    (row : get v₃ 0 = addr (atIndex a i)) (valV₃ : get v₃ 10 = mismatch m a i) :
    Runs e m a v₃ (search m a i (n+1))
      (quiet e 21 :: quiet e 22 ::
        (if hit m a i then finishLog e a else
          readLog e 23 (a.query+40) :: quiet e 24 :: quiet e 25 :: quiet e 26 :: scan e m a (i+1) n)) := by
  let t := (v₃.setPState (AddWithCarry64 (mismatch m a i) (~~~0) true).2).advancePC
  have cmp : e.prog.evalInst (regOp .SUBS .xzr (r 10) .xzr) v₃ = t := by
    have eq (s : State) : e.prog.evalInst (regOp .SUBS .xzr (r 10) .xzr) s =
        (s.setPState (AddWithCarry64 (get s 10) (~~~0) true).2).advancePC := by rfl
    rw [eq]
    change get v₃ 10 = _ at valV₃
    rw [valV₃]
  have pt : t.pc = pcAt e 22 := advancePcAt (s := v₃.setPState _) h.pc
  have loaded : e.prog.CodeLoaded v₃.mem := h.mem.symm ▸ ha.2.loaded
  have third : Fragment e v₃ t (quiet e 21) :=
    one (s := v₃) (i := ⟨21,by decide⟩) ha.1 loaded h.running h.pc rfl rfl cmp
      (Event.mk.injEq .. |>.mpr ⟨h.pc,h.sp,rfl,rfl⟩)
  have fourth : Fragment e t (e.prog.evalInst (.bCond .EQ 24) t) (quiet e 22) :=
    one (s := t) (i := ⟨22,by decide⟩) ha.1 loaded h.running pt rfl rfl rfl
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
    have T : Ready e a 28 (t.setPC (t.pc+24)) :=
      ⟨pcForward pt 24 (by decide),h.running,h.mem,h.sp,h.fp,h.right,h.out,h.saved⟩
    obtain ⟨f,walk,post⟩ := finish he ha _ T i (Nat.lt_trans lt (countBound he)) index
    exact ⟨f,third _ _ (fourth _ _ walk),post⟩
  · rw [ite_eq_right same] at fourth
    rw [ite_eq_right same,ite_eq_right same]
    have T : Ready e a 23 t.advancePC :=
      ⟨advancePcAt pt,h.running,h.mem,h.sp,h.fp,h.right,h.out,h.saved⟩
    obtain ⟨f,walk,post⟩ := advance he ha i n lt next _ T index row
    exact ⟨f,third _ _ (fourth _ _ walk),post⟩

private theorem compare24 {e : Env} {m : Lantern.Reference.Memory} {a : Args}
    (he : Entry m a) (ha : admitted e m a) (i n : Nat) (lt : i < a.count)
    (next : ∀ t, Ready e a 3 t → get t 9 = addr (i+1) → get t 0 = addr (atIndex a (i+1)) →
      Runs e m a t (search m a (i+1) n) (scan e m a (i+1) n))
    (s : State) (h : Ready e a 17 s) (ix : get s 9 = addr i)
    (row : get s 0 = addr (atIndex a i)) (tag : get s 10 =
      (addr (u64At m (atIndex a i+0)) ^^^ addr (u64At m (a.query+0))) |||
      (addr (u64At m (atIndex a i+8)) ^^^ addr (u64At m (a.query+8))) |||
      (addr (u64At m (atIndex a i+16)) ^^^ addr (u64At m (a.query+16)))) :
    Runs e m a s (search m a i (n+1))
      (readLog e 17 (atIndex a i + 24) :: readLog e 18 (a.query+24) ::
      quiet e 19 :: quiet e 20 :: quiet e 21 :: quiet e 22 ::
        (if hit m a i then finishLog e a else
          readLog e 23 (a.query+40) :: quiet e 24 :: quiet e 25 :: quiet e 26 :: scan e m a (i+1) n)) := by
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
      rw [show atIndex a i + 24 = a.table + (pos a i+24) from Nat.add_assoc ..]
      exact addr_within_sub he.tableFit (by have := fitAt he lt;omega : pos a i+24+8 ≤ a.count*a.stride) hj)
  obtain ⟨second,C,_,ixC,rowC⟩ := readStep ha (s:=b) B 12 1 24 (a.query+24) (by decide) (by decide) rfl
    (by rw [B.right,← BitVec.ofNat_add]) (fun _ hj => Or.inr (addr_within_sub he.queryFit (by decide : 24+8 ≤ 56) hj))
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

private theorem compare16 {e : Env} {m : Lantern.Reference.Memory} {a : Args}
    (he : Entry m a) (ha : admitted e m a) (i n : Nat) (lt : i < a.count)
    (next : ∀ t, Ready e a 3 t → get t 9 = addr (i+1) → get t 0 = addr (atIndex a (i+1)) →
      Runs e m a t (search m a (i+1) n) (scan e m a (i+1) n))
    (s : State) (h : Ready e a 13 s) (ix : get s 9 = addr i)
    (row : get s 0 = addr (atIndex a i)) (tag : get s 10 =
      (addr (u64At m (atIndex a i+0)) ^^^ addr (u64At m (a.query+0))) |||
      (addr (u64At m (atIndex a i+8)) ^^^ addr (u64At m (a.query+8)))) :
    Runs e m a s (search m a i (n+1))
      (readLog e 13 (atIndex a i + 16) :: readLog e 14 (a.query+16) ::
      quiet e 15 :: quiet e 16 :: readLog e 17 (atIndex a i + 24) :: readLog e 18 (a.query+24) ::
      quiet e 19 :: quiet e 20 :: quiet e 21 :: quiet e 22 ::
        (if hit m a i then finishLog e a else
          readLog e 23 (a.query+40) :: quiet e 24 :: quiet e 25 :: quiet e 26 :: scan e m a (i+1) n)) := by
  let x := addr (u64At m (atIndex a i+16))
  let y := addr (u64At m (a.query+16))
  let b := (put s 11 x).advancePC
  let c := (put b 12 y).advancePC
  let u := (put c 11 (x ^^^ y)).advancePC
  let v := (put u 10 (get s 10 ||| (x ^^^ y))).advancePC
  obtain ⟨first,B,_,ixB,rowB⟩ := readStep ha h 11 0 16 (atIndex a i+16) (by decide) (by decide) rfl
    (by rw [row,← BitVec.ofNat_add]) (by
      intro j hj
      apply Or.inl
      rw [show atIndex a i + 16 = a.table + (pos a i+16) from Nat.add_assoc ..]
      exact addr_within_sub he.tableFit (by have := fitAt he lt;omega : pos a i+16+8 ≤ a.count*a.stride) hj)
  obtain ⟨second,C,_,ixC,rowC⟩ := readStep ha (s:=b) B 12 1 16 (a.query+16) (by decide) (by decide) rfl
    (by rw [B.right,← BitVec.ofNat_add]) (fun _ hj => Or.inr (addr_within_sub he.queryFit (by decide : 16+8 ≤ 56) hj))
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

private theorem compare8 {e : Env} {m : Lantern.Reference.Memory} {a : Args}
    (he : Entry m a) (ha : admitted e m a) (i n : Nat) (lt : i < a.count)
    (next : ∀ t, Ready e a 3 t → get t 9 = addr (i+1) → get t 0 = addr (atIndex a (i+1)) →
      Runs e m a t (search m a (i+1) n) (scan e m a (i+1) n))
    (s : State) (h : Ready e a 9 s) (ix : get s 9 = addr i)
    (row : get s 0 = addr (atIndex a i)) (tag : get s 10 =
      (addr (u64At m (atIndex a i+0)) ^^^ addr (u64At m (a.query+0)))) :
    Runs e m a s (search m a i (n+1))
      (readLog e 9 (atIndex a i + 8) :: readLog e 10 (a.query+8) ::
      quiet e 11 :: quiet e 12 :: readLog e 13 (atIndex a i + 16) :: readLog e 14 (a.query+16) ::
      quiet e 15 :: quiet e 16 :: readLog e 17 (atIndex a i + 24) :: readLog e 18 (a.query+24) ::
      quiet e 19 :: quiet e 20 :: quiet e 21 :: quiet e 22 ::
        (if hit m a i then finishLog e a else
          readLog e 23 (a.query+40) :: quiet e 24 :: quiet e 25 :: quiet e 26 :: scan e m a (i+1) n)) := by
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
      rw [show atIndex a i + 8 = a.table + (pos a i+8) from Nat.add_assoc ..]
      exact addr_within_sub he.tableFit (by have := fitAt he lt;omega : pos a i+8+8 ≤ a.count*a.stride) hj)
  obtain ⟨second,C,_,ixC,rowC⟩ := readStep ha (s:=b) B 12 1 8 (a.query+8) (by decide) (by decide) rfl
    (by rw [B.right,← BitVec.ofNat_add]) (fun _ hj => Or.inr (addr_within_sub he.queryFit (by decide : 8+8 ≤ 56) hj))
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
  obtain ⟨f,walk,post⟩ := compare16 he ha i n lt next v V
    (ixv.trans (ixu.trans (ixC.trans (ixB.trans ix)))) (rowv.trans (rowu.trans (rowC.trans (rowB.trans row)))) valv
  exact ⟨f,first _ _ (second _ _ (stepu _ _ (stepv _ _ walk))),post⟩

private theorem inspectRow {e : Env} {m : Lantern.Reference.Memory} {a : Args}
    (he : Entry m a) (ha : admitted e m a) (i n : Nat) (lt : i < a.count)
    (next : ∀ t, Ready e a 3 t → get t 9 = addr (i+1) → get t 0 = addr (atIndex a (i+1)) →
      Runs e m a t (search m a (i+1) n) (scan e m a (i+1) n))
    (s : State) (h : Ready e a 6 s) (ix : get s 9 = addr i) (row : get s 0 = addr (atIndex a i)) :
    Runs e m a s (search m a i (n+1))
      (readLog e 6 (atIndex a i) :: readLog e 7 a.query :: quiet e 8 :: readLog e 9 (atIndex a i + 8) :: readLog e 10 (a.query+8) ::
      quiet e 11 :: quiet e 12 :: readLog e 13 (atIndex a i + 16) :: readLog e 14 (a.query+16) ::
      quiet e 15 :: quiet e 16 :: readLog e 17 (atIndex a i + 24) :: readLog e 18 (a.query+24) ::
      quiet e 19 :: quiet e 20 :: quiet e 21 :: quiet e 22 ::
        (if hit m a i then finishLog e a else
          readLog e 23 (a.query+40) :: quiet e 24 :: quiet e 25 :: quiet e 26 :: scan e m a (i+1) n)) := by
  let x := addr (u64At m (atIndex a i))
  let y := addr (u64At m a.query)
  let b := (put s 10 x).advancePC
  let c := (put b 11 y).advancePC
  let d := (put c 10 (x ^^^ y)).advancePC
  obtain ⟨first,B,v,ixB,rowB⟩ := readStep ha h 10 0 0 (atIndex a i) (by decide) (by decide) rfl
    (by rw [row];exact BitVec.add_zero _) (fun _ hj => Or.inl (addr_within_sub he.tableFit (show pos a i+8 ≤ a.count*a.stride by have := fitAt he lt; omega) hj))
  obtain ⟨second,C,w,ixC,rowC⟩ := readStep ha (s := b) B 11 1 0 a.query (by decide) (by decide) rfl
    (by rw [B.right];exact BitVec.add_zero _) (fun _ hj => Or.inr (addr_within_sub he.queryFit (by decide : 0+8 ≤ 56) hj))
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
    (s : State) (h : Ready e a 3 s) (ix : get s 9 = addr i) (row : get s 0 = addr (atIndex a i)) :
    Runs e m a s (search m a i n) (scan e m a i n) := by
  induction n generalizing i s with
  | _ =>
    let x := addr i
    let y := addr (u64At m (a.query+32))
    let b := (put s 10 y).advancePC
    let t := (b.setPState (AddWithCarry64 x (~~~y) true).2).advancePC
    obtain ⟨first,B,v,ixB,rowB⟩ := readStep ha h 10 1 32 (a.query+32) (by decide) (by decide) rfl
      (by rw [h.right,← BitVec.ofNat_add]) (fun _ hj => Or.inr (addr_within_sub he.queryFit (by decide : 32+8 ≤ 56) hj))
    have cmp : e.prog.evalInst (regOp .SUBS .xzr (r 9) (r 10)) b = t := by
      rw [cmpStep]
      simp (config := {decide := true}) only [t,b,getNext,getPutOther,getPutSame,ix,x]
    have pt : t.pc = pcAt e 5 := advancePcAt (s := b.setPState _) B.pc
    have loaded : e.prog.CodeLoaded s.mem := h.mem.symm ▸ ha.2.loaded
    have second : Fragment e b t (quiet e 4) :=
      one (s := b) (i := ⟨4,by decide⟩) ha.1 loaded h.running B.pc rfl rfl cmp
        (Event.mk.injEq .. |>.mpr ⟨B.pc,h.sp,rfl,rfl⟩)
    have third : Fragment e t (e.prog.evalInst (.bCond .CS 88) t) (quiet e 5) :=
      one (s := t) (i := ⟨5,by decide⟩) ha.1 loaded h.running pt rfl rfl rfl
        (Event.mk.injEq .. |>.mpr ⟨pt,h.sp,rfl,rfl⟩)
    have branch : e.prog.evalInst (.bCond .CS 88) t =
        if i < a.count then t.advancePC else t.setPC (t.pc+88) := by
      change (if (AddWithCarry64 x (~~~y) true).2.c then t.setPC (t.pc+88) else t.advancePC) = _
      have bound := countBound he
      have xx : x.toNat = i := Nat.mod_eq_of_lt (by omega)
      have yy : y.toNat = a.count := (FindNode.word _ _).trans he.countEq
      rw [subC]
      simp only [decide_eq_true_eq,xx,yy,← Nat.not_lt,ite_not]
    rw [branch] at third
    rw [scan]
    first
    | (have no : ¬i < a.count := by omega
       rw [ite_eq_right no] at third
       have T : Ready e a 27 (t.setPC (t.pc+88)) :=
         ⟨pcForward pt 88 (by decide),h.running,h.mem,h.sp,h.fp,B.right,B.out,B.saved⟩
       obtain ⟨f,walk,post⟩ := miss he ha _ T
       exact ⟨f,first _ _ (second _ _ (third _ _ walk)),post⟩)
    | (rename_i k ih
       have lt : i < a.count := by omega
       rw [ite_eq_left lt] at third
       have T : Ready e a 6 t.advancePC :=
         ⟨advancePcAt pt,h.running,h.mem,h.sp,h.fp,B.right,B.out,B.saved⟩
       obtain ⟨f,walk,post⟩ := inspectRow he ha i k lt (ih (i+1) (by omega)) _ T
         (ixB.trans ix) (rowB.trans row)
       exact ⟨f,first _ _ (second _ _ (third _ _ walk)),post⟩)

def footprint (e : Env) (m : Lantern.Reference.Memory) (a : Args) :=
  readLog e 0 (a.query+48) :: quiet e 1 :: quiet e 2 :: scan e m a 0 a.count


theorem execution (e : Env) (m : Lantern.Reference.Memory) (a : Args)
    (he : Entry m a) (ha : admitted e m a) :
    Runs e m a e.state (ref m a) (footprint e m a) := by
  have pc : e.state.pc = pcAt e 0 := by simpa [pcAt,ha.1.offset] using ha.2.pc
  have init : Ready e a 0 e.state :=
    ⟨pc,ha.2.running,rfl,rfl,rfl,ha.2.argRegs 1 (by simp [argsList]),
      ha.2.argRegs 2 (by simp [argsList]),fun _ _ _ => rfl⟩
  let b := (put e.state 10 (addr (u64At m (a.query+48)))).advancePC
  obtain ⟨read,B,v,_,ptr⟩ := readStep ha init 10 1 48 (a.query+48) (by decide) (by decide) rfl
    (by rw [init.right,← BitVec.ofNat_add]) (fun _ hj => Or.inr (addr_within_sub he.queryFit (by decide : 48+8 ≤ 56) hj))
  let c := (put b 0 (addr (atIndex a 0))).advancePC
  have add : e.prog.evalInst (regOp .ADD (r 0) (r 0) (r 10)) b = c := by
    change get b 0 = _ at ptr
    change get b 10 = _ at v
    have row : get e.state 0 = addr a.table := ha.2.argRegs 0 (by simp [argsList])
    rw [addRegStep,ptr,row,v,he.startEq,← BitVec.ofNat_add];rfl
  have second : Fragment e b c (quiet e 1) :=
    one (s := b) (i := ⟨1,by decide⟩) ha.1 ha.2.loaded ha.2.running B.pc rfl rfl add
      (Event.mk.injEq .. |>.mpr ⟨B.pc,rfl,rfl,rfl⟩)
  have pc2 : c.pc = pcAt e 2 := advancePcAt (s := put b 0 _) B.pc
  let s := (put c 9 0).advancePC
  have third : Fragment e c s (quiet e 2) :=
    one (s := c) (i := ⟨2,by decide⟩) ha.1 ha.2.loaded ha.2.running pc2 rfl rfl
      (movZStep e.prog c 9 0) (Event.mk.injEq .. |>.mpr ⟨pc2,rfl,rfl,rfl⟩)
  have ready : Ready e a 3 s := by
    refine ⟨advancePcAt (s := put c 9 0) pc2,ha.2.running,rfl,rfl,rfl,?_,?_,?_⟩
    · simp (config := {decide := true}) only [s,c,b,getNext,getPutOther,init.right]
    · simp (config := {decide := true}) only [s,c,b,getNext,getPutOther,init.out]
    · intro j lo up
      simp only [s,c,b,getNext,getPutOther _ _ _ _ (apartReg lo up (by decide : 9 < 18)),
        getPutOther _ _ _ _ (apartReg lo up (by decide : 0 < 18)),
        getPutOther _ _ _ _ (apartReg lo up (by decide : 10 < 18))]
  obtain ⟨f,walk,post⟩ := loop he ha a.count 0 (Nat.zero_add _) s ready
    (by simp only [s,getNext,getPutSame _ 9 _ (by decide)]; rfl)
    (by simp (config := {decide := true}) only [s,c,getNext,getPutOther,getPutSame])
  rw [ref_eq]
  exact ⟨f,read _ _ (second _ _ (third _ _ walk)),post⟩

private structure Safe (e : Env) (a : Args) (l : List Event) (fuel : Nat) : Prop where
  sp : ∀ ev ∈ l, ev.low = e.state.sp
  silent : calls e l = []
  accesses : ∀ x ∈ l.flatMap Event.accesses,
    x = ⟨true, addr a.out, 8⟩ ∨ (∃ d, d+8 ≤ a.count*a.stride ∧ x = ⟨false,addr (a.table+d),8⟩) ∨
      ∃ d, d+8 ≤ 56 ∧ x = ⟨false,addr (a.query+d),8⟩
  steps : l.length ≤ fuel

private theorem Safe.add {e : Env} {a : Args} {l : List Event} {fuel : Nat}
    (h : Safe e a l fuel) (i : Nat) (xs : List DataAccess)
    (ok : ∀ x ∈ xs, x = ⟨true, addr a.out, 8⟩ ∨ (∃ d, d+8 ≤ a.count*a.stride ∧ x = ⟨false,addr (a.table+d),8⟩) ∨
      ∃ d, d+8 ≤ 56 ∧ x = ⟨false,addr (a.query+d),8⟩) :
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
    (h : Safe e a l fuel) (i d : Nat) (ok : d+8 ≤ 56) :
    Safe e a (readLog e i (a.query+d) :: l) (fuel+1) :=
  h.add i _ (fun _ hx => Or.inr (Or.inr ⟨d,ok,List.mem_singleton.mp hx⟩))

private theorem Safe.row {e : Env} {a : Args} {l : List Event} {fuel : Nat}
    (h : Safe e a l fuel) (i d : Nat) (ok : d+8 ≤ a.count*a.stride) :
    Safe e a (readLog e i (a.table+d) :: l) (fuel+1) :=
  h.add i _ (fun _ hx => Or.inr (Or.inl ⟨d,ok,List.mem_singleton.mp hx⟩))

private theorem safeFinish (e : Env) (a : Args) :
    Safe e a (finishLog e a) 3 := by
  have nil : Safe e a [] 0 := ⟨by simp,rfl,by simp,by simp⟩
  have tail := (nil.skip 30).skip 29
  exact tail.add 28 [⟨true,addr a.out,8⟩] (by simp)

private theorem safe (e : Env) (m : Lantern.Reference.Memory) (a : Args)
    (he : Entry m a) (d k : Nat) (fit : d+k ≤ a.count) :
    Safe e a (scan e m a d k) (24*k+7) := by
  induction k generalizing d with
  | zero =>
    rw [scan]
    exact ((((safeFinish e a).skip 27).skip 5).skip 4).query 3 32 (by decide)
  | succ k ih =>
    have tail := ih (d+1) (by omega)
    have extend {l : List Event} {fuel : Nat} (h : Safe e a l fuel) :=
      (((((((((((((((((((h.skip 22).skip 21).skip 20).skip 19).query 18 24 (by decide)).row 17 (pos a d+24)
        (by have := fitAt he (by omega : d < a.count); omega)).skip 16).skip 15).query 14 16 (by decide)).row 13 (pos a d+16)
        (by have := fitAt he (by omega : d < a.count); omega)).skip 12).skip 11).query 10 8 (by decide)).row 9 (pos a d+8)
        (by have := fitAt he (by omega : d < a.count); omega)).skip 8).query 7 0 (by decide)).row 6 (pos a d+0)
        (by have := fitAt he (by omega : d < a.count); omega)).skip 5).skip 4).query 3 32 (by decide)
    rw [scan]
    split
    · rw [show atIndex a d+8 = a.table + (pos a d+8) from Nat.add_assoc ..,
          show atIndex a d+16 = a.table + (pos a d+16) from Nat.add_assoc ..,
          show atIndex a d+24 = a.table + (pos a d+24) from Nat.add_assoc ..]
      have done := extend (safeFinish e a)
      exact ⟨done.sp,done.silent,done.accesses,Nat.le_trans done.steps (by omega)⟩
    · rw [show atIndex a d+8 = a.table + (pos a d+8) from Nat.add_assoc ..,
          show atIndex a d+16 = a.table + (pos a d+16) from Nat.add_assoc ..,
          show atIndex a d+24 = a.table + (pos a d+24) from Nat.add_assoc ..]
      rw [show 24*(k+1)+7 = 24*k+7+24 by omega]
      exact extend ((((tail.skip 26).skip 25).skip 24).query 23 40 (by decide))

private theorem safety (e : Env) (m : Lantern.Reference.Memory) (a : Args) (he : Entry m a) :
    Safe e a (footprint e m a) (stepBound m a) :=
  (((safe e m a he 0 a.count (by omega)).skip 2).skip 1).query 0 48 (by decide)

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
    have col (d : Nat) (ok : d+8 ≤ 32) :
        u64At m₁ (atIndex a i+d) = u64At m₂ (atIndex a i+d) := by
      unfold atIndex
      rw [Nat.add_assoc]
      exact fields a.table _ (pos a i+d) (by have := fitAt he lt;omega) he.tableFit (fun _ h => Or.inl h)
    have key (d : Nat) (ok : d+8 ≤ 56) := fields a.query _ d ok he.queryFit (fun _ h => Or.inr h)
    unfold hit
    rw [col 8 (by decide),col 16 (by decide),col 24 (by decide),
        key 8 (by decide),key 16 (by decide),key 24 (by decide)]
    have r0 := col 0 (by decide)
    have k0 := key 0 (by decide)
    simp only [Nat.add_zero] at r0 k0
    rw [r0,k0]
  have aux (k d : Nat) (fit : d+k ≤ a.count) :
      scan e₁ m₁ a d k = scan e₂ m₂ a d k := by
    induction k generalizing d with
    | zero => simp [scan,readLog,quiet,finishLog,pcAt,hp.1,hp.2.2.2.2.2.1]
    | succ k ih =>
      have same := ih (d+1) (by omega)
      have eq := agree d (by omega)
      simp only [scan,readLog,quiet,finishLog,pcAt,hp.1,hp.2.2.2.2.2.1,eq,same]
  have all := aux a.count 0 (by omega)
  simp only [footprint,all,readLog,quiet,pcAt,hp.1,hp.2.2.2.2.2.1]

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

abbrev ControlTrace := Lantern.Reference.FindNode.ControlTrace machine controlExecution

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
private def sampleData (_q : Lantern.Reference.Address) : BitVec 8 :=
  0
private def sampleMem : Arm64.Memory := {
  cells := fun p => if sampleBase.toNat ≤ p.toNat ∧ p.toNat < sampleBase.toNat + 124 then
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
  textBytes := 124
  calleeName := fun _ => ""
  mkEvent := event
  stackBytes := 0
  entryOffset := 0
}

private theorem sampleLoaded : (sampleProg).CodeLoaded (sampleMem) := by
  unfold Program.CodeLoaded
  refine ⟨by decide, by decide, ?_⟩
  intro i hi
  change i < 124 at hi
  have hp : (sampleBase + addr i).toNat = 0x37b040 + i := by
    rw [BitVec.toNat_add, BitVec.toNat_ofNat, show sampleBase.toNat = 0x37b040 from rfl,
      Nat.mod_eq_of_lt (by omega : i < 2 ^ 64), Nat.mod_eq_of_lt (by omega)]
  have hi' : (sampleBase + addr i - sampleBase).toNat = i := by
    rw [show sampleBase + addr i - sampleBase = addr i by bv_omega]
    rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]
  have hc : (sampleMem).cells (sampleBase + addr i) = some (some Perm.rx, (sampleProg).code[i]) := by
    simp only [sampleMem, hp, show sampleBase.toNat = 0x37b040 from rfl, hi']
    rw [ite_eq_left (by omega : 0x37b040 ≤ 0x37b040 + i ∧ 0x37b040 + i < 0x37b040 + 124),
      getElem!_pos (sampleProg).code i hi]
  change (sampleMem).read8 (sampleBase + addr i) = _ ∧ (sampleMem).perm (sampleBase + addr i) = some Perm.rx ∧
    (sampleMem).isLazyFree (sampleBase + addr i) = false
  simp [Arm64.Memory.read8, Arm64.Memory.perm, Arm64.Memory.isLazyFree, hc] <;> exact ⟨rfl, rfl⟩

private theorem samplePerm (q : Lantern.Reference.Address) (hq : 0x37b040 + 124 ≤ q.toNat) :
    (sampleMem).canRead q 1 = true ∧ (sampleMem).canWrite q 1 = true := by
  have hc : (sampleMem).cells q = some (some Perm.rw, sampleData q) := by
    change (if 0x37b040 ≤ q.toNat ∧ q.toNat < 0x37b040 + 124 then _ else _) = _
    rw [ite_eq_right (by omega : ¬(0x37b040 ≤ q.toNat ∧ q.toNat < 0x37b040 + 124))]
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
      change 0x37b040 ≤ q.toNat ∧ q.toNat < 0x37b040 + 124 at h
      omega
    · intro q hq
      change 0x3000000 - 0 ≤ q.toNat ∧ q.toNat < 0x3000000 at hq
      omega
    · intro q hq
      change (0x2000038 ≤ q.toNat ∧ q.toNat < 0x2000038 + 0) ∨
        (0x2010000 ≤ q.toNat ∧ q.toNat < 0x2010000 + 56) at hq
      exact ((samplePerm) q (by omega)).1
    · intro q hq
      change 0x2100000 ≤ q.toNat ∧ q.toNat < 0x2100000 + 8 at hq
      exact (samplePerm) q (by omega)


end Lantern.ARM64.FindNode
