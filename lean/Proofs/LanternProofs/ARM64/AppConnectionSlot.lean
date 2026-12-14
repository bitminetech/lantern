import LanternProofs.ARM64.lantern_seen_size.Execution
import LanternReference.GetMaxPayloadGasLimit
import LanternReference.AppConnectionSlot
import LanternModels.ARM64.lantern_app_api_slotImage
import LanternModels.ARM64.lantern_app_met_slotImage
import LanternProofs.ARM64.lantern_app_store_slot.Loop

namespace Lantern.ARM64.AppConnectionSlot

open Arm64 Lantern.Contract Lantern.Models Lantern.Models.ARM64
open Lantern.Reference Lantern.Reference.AppConnectionSlot
open Lantern.Proofs.ARM64.Contract Lantern.Proofs.ARM64.Helpers Lantern.Proofs.ARM64.Helpers.Mem
open Lantern.Proofs.ARM64.lantern_app_store_slot
  (r get put load movZ regOp retInst event loadStep movZStep immOp subResult cmpStep subC subZ addRegStep subRegStep retStep
    getPutSame getPutOther getNext getPc pcAt advancePcAt pcForward)

set_option linter.unusedSimpArgs false
set_option maxHeartbeats 2400000
set_option maxRecDepth 6144

private abbrev contract := spec .api

theorem metbytes0 : lantern_app_met_slot.bytes0.data = lantern_app_api_slot.bytes0.data := by decide
theorem metwords0 : lantern_app_met_slot.words0 = lantern_app_api_slot.words0 := by decide

abbrev stepBound (_ : Lantern.Reference.Memory) (_ : Args) : Nat := 20

abbrev words := lantern_app_api_slot.words0


private abbrev field (dst base : Nat) (off : BitVec 64) : Instr :=
  .ldr .W64 .X64 false (r dst) (.Offset (r base) off)
private abbrev absent : Instr := .moveWide .W64 .MOVN (r 9) 0 0
private def publish : Instr := .str .X64 (r 9) (.Offset (r 2) 0)

open Lantern.Proofs.ARM64.lantern_seen_size (lsl lsr lslStep lsrStep)
private abbrev product := Instr.dataProc3 .W64 .MADD (r 9) (r 9) (r 10) .xzr

def instrs : Array Instr :=
  #[field 9 1 0, lsl 9 9 32, lsr 9 9 32, field 10 1 8, regOp .SUBS .xzr (r 9) (r 10),
    .bCond .CS 44, field 10 1 16, product, regOp .ADD (r 0) (r 0) (r 9),
    field 10 0 0, field 11 1 0, lsr 11 11 32, regOp .SUBS .xzr (r 10) (r 11),
    .bCond .NE 12, field 10 0 8, .cbz .W64 true (r 10) 8,
    absent, publish, movZ 0 0, retInst]

theorem decoded (i : Fin 20) : decode (words)[i.val]! = some (instrs)[i.val]! := by decide +revert

def program (e : Env) : Program := .ofWords e.base (words).toList

structure Image (e : Env) : Prop where
  offset : e.entryOffset = 0
  size : e.textBytes = 80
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
    (placed : e.prog.CodeLoaded s.mem) {i : Fin 20} (pc : s.pc = pcAt e i.val) :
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
  have hsize : e.prog.code.length = 80 := by
    rw [h.prog, program, ofWords_code_length]
    decide
  have hbase : e.prog.base = e.base := by rw [h.prog, program]; rfl
  have hout : ¬Within out 8 (e.prog.base + addr i) := fun hw => by
    apply apart _ hw
    rw [hbase, hsize] at hfit
    have hi' : i < 80 := hsize ▸ hi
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

private theorem one {e : Env} {s t : State} {ev : Event} {i : Fin 20}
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
  [⟨pcAt e 17,e.state.sp,[⟨true,addr a.out,8⟩],none⟩, quiet e 18, quiet e 19]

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

private theorem finish {e : Env} {m : Lantern.Reference.Memory} {a : Args}
    (he : Entry m a) (ha : admitted e m a) (b : State) (h : Ready e a 17 b)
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
  have pc : c.pc = pcAt e 18 :=
    advancePcAt (s := b.setMem (e.state.mem.write64 (addr a.out) val)) pb
  have pd : d.pc = pcAt e 19 := advancePcAt (s := put c 0 0) pc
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
  have hit := fetch (s := d) (i := ⟨19,by decide⟩) ha.1 loaded' pd
  change _ = some retInst at hit
  have done := DWalk.last (s := d) (prog := e.prog) (mkEv := e.mkEvent) h.running
    hit (by rfl) (by rw [last]; exact h.running)
  have obs : e.mkEvent retInst d = quiet e 19 := by
    rw [ha.1.mkEvent]
    exact Event.mk.injEq .. |>.mpr ⟨pd,h.sp,rfl,rfl⟩
  rw [last,obs] at done

  have second : Fragment e b c ⟨pcAt e 17,e.state.sp,[⟨true,addr a.out,8⟩],none⟩ := by
    apply one (s := b) (i := ⟨17,by decide⟩) ha.1 loaded h.running pb rfl rfl store
    exact Event.mk.injEq .. |>.mpr ⟨pb,h.sp,congrArg (fun p => [DataAccess.mk true p 8])
        ((BitVec.add_zero (get b 2)).trans out),rfl⟩
  have third : Fragment e c d (quiet e 18) :=
    one (s := c) (i := ⟨18,by decide⟩) ha.1 loaded' h.running pc rfl rfl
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

private theorem miss {e : Env} {m : Lantern.Reference.Memory} {a : Args}
    (he : Entry m a) (ha : admitted e m a) (s : State) (h : Ready e a 16 s) :
    Runs e m a s missing (quiet e 16 :: finishLog e a) := by
  let b := (put s 9 (addr missing)).advancePC
  have op : e.prog.evalInst absent s = b := by rfl
  have first : Fragment e s b (quiet e 16) :=
    one (i := ⟨16,by decide⟩) ha.1 (h.mem.symm ▸ ha.2.loaded) h.running h.pc rfl rfl op
      (Event.mk.injEq .. |>.mpr ⟨h.pc,h.sp,rfl,rfl⟩)
  have B : Ready e a 17 b := by
    refine ⟨advancePcAt (s := put s 9 _) h.pc,h.running,h.mem,h.sp,h.fp,?_,?_,?_⟩
    · simp (config := {decide := true}) only [b,getNext,getPutOther,h.right]
    · simp (config := {decide := true}) only [b,getNext,getPutOther,h.out]
    · intro j lo up
      simp only [b,getNext,getPutOther _ _ _ _ (apartReg lo up (by decide : 9 < 18)),h.saved j lo up]
  obtain ⟨f,walk,post⟩ := finish he ha b B missing (by decide)
    (by simp only [b,getNext,getPutSame _ 9 _ (by decide)])
  exact ⟨f,first _ _ walk,post⟩

private theorem readStep {e : Env} {m : Lantern.Reference.Memory} {a : Args}
    (ha : admitted e m a) {s : State} {i : Nat} (h : Ready e a i s)
    (dst base off p : Nat) (small : dst = 10 ∨ dst = 11)
    (hi : i < 20) (op : instrs[i]! = field dst base (addr off))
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
    · rcases small with rfl|rfl <;> simp (config := {decide := true}) only [b,getNext,getPutOther,h.right]
    · rcases small with rfl|rfl <;> simp (config := {decide := true}) only [b,getNext,getPutOther,h.out]
    · intro j lo up
      simp only [b,getNext,getPutOther _ _ _ _ (apartReg lo up (show dst < 18 by omega)),h.saved j lo up]
    all_goals rcases small with rfl|rfl <;> simp (config := {decide := true}) only [b,getNext,getPutSame,getPutOther]


private theorem productStep (p : Program) (s : State) :
    p.evalInst product s = (put s 9 (get s 9 * get s 10)).advancePC := by
  simp [Program.evalInst,execInstWithSvc,State.readReg,State.writeReg,show s.readReg64 .xzr = 0#64 from rfl]
  <;> rfl


private theorem Ready.write {e : Env} {a : Args} {i : Nat} {s : State}
    (h : Ready e a i s) (j : Nat) (v : BitVec 64) (ok : j = 0 ∨ j = 9 ∨ j = 10 ∨ j = 11) :
    Ready e a (i+1) (put s j v).advancePC := by
  refine ⟨advancePcAt (s := put s j v) h.pc,h.running,h.mem,h.sp,h.fp,?_,?_,?_⟩
  · rcases ok with rfl|rfl|rfl|rfl <;> simp (config := {decide := true}) only [getNext,getPutOther,h.right]
  · rcases ok with rfl|rfl|rfl|rfl <;> simp (config := {decide := true}) only [getNext,getPutOther,h.out]
  · intro k lo up
    simp only [getNext,getPutOther _ _ _ _ (apartReg lo up (show j < 18 by omega)),h.saved k lo up]

private theorem initialLoad {e : Env} {m : Lantern.Reference.Memory} {a : Args}
    (ha : admitted e m a) (he : Entry m a) (s : State) (h : Ready e a 0 s) :
    let b := (put s 9 (addr (u64At m a.query))).advancePC
    Fragment e s b (readLog e 0 a.query) ∧ Ready e a 1 b ∧
      get b 9 = addr (u64At m a.query) ∧ get b 0 = get s 0 := by
  intro b
  have loc : get s 1 + addr 0 = addr a.query := (BitVec.add_zero _).trans h.right
  have perm : s.mem.canRead (get s 1 + addr 0) 8 = true := by
    rw [loc,h.mem]
    exact canRead8_of_canRead1 _ _ (fun _ hj => ha.2.readPerm _
      (Or.inr (addr_within_sub he.queryFit (by decide : 0+8 ≤ 24) hj)))
  refine ⟨?_,h.write _ _ (by decide),?_,?_⟩
  · apply one (s := s) (i := ⟨0,by decide⟩) ha.1 (h.mem.symm ▸ ha.2.loaded) h.running h.pc rfl rfl
    · change e.prog.evalInst (field 9 1 (addr 0)) s = _
      rw [loadField _ _ _ _ _ perm,loc,h.mem,uintRead e ha]
    · exact Event.mk.injEq .. |>.mpr ⟨h.pc,h.sp,congrArg (fun p => [DataAccess.mk false p 8]) loc,rfl⟩
  · simp (config := {decide := true}) only [b,getNext,getPutSame]
  · simp (config := {decide := true}) only [b,getNext,getPutOther]


private def stateResult (m : Lantern.Reference.Memory) (a : Args) :=
  if u64At m (slot m a+8) = 0 then missing else offset m a

private def slotResult (m : Lantern.Reference.Memory) (a : Args) :=
  if u64At m (slot m a) = generation m a then stateResult m a else missing

private theorem inTable {m : Lantern.Reference.Memory} {a : Args}
    (he : Entry m a) (lt : index m a < a.count) : Fits (slot m a) 16 := by
  have := fitAt he lt
  have hf := he.tableFit
  unfold slot
  unfold Fits at hf ⊢
  omega

private theorem below {m : Lantern.Reference.Memory} {a : Args} (he : Entry m a) (lt : index m a < a.count) :
    offset m a < 2^64 := Nat.lt_trans (offsetBound he lt) (by decide)


def stateLog (e : Env) (m : Lantern.Reference.Memory) (a : Args) :=
  readLog e 14 (slot m a+8) :: quiet e 15 ::
    (if u64At m (slot m a+8) = 0 then quiet e 16 :: finishLog e a else finishLog e a)

def genLog (e : Env) (m : Lantern.Reference.Memory) (a : Args) :=
  readLog e 9 (slot m a) :: readLog e 10 a.query :: quiet e 11 :: quiet e 12 :: quiet e 13 ::
    (if u64At m (slot m a) = generation m a then stateLog e m a else quiet e 16 :: finishLog e a)

def entryLog (e : Env) (m : Lantern.Reference.Memory) (a : Args) :=
  readLog e 6 (a.query+16) :: quiet e 7 :: quiet e 8 :: genLog e m a

def footprint (e : Env) (m : Lantern.Reference.Memory) (a : Args) :=
  readLog e 0 a.query :: quiet e 1 :: quiet e 2 :: readLog e 3 (a.query+8) :: quiet e 4 :: quiet e 5 ::
    (if index m a < a.count then entryLog e m a else quiet e 16 :: finishLog e a)

private theorem checkState {e : Env} {m : Lantern.Reference.Memory} {a : Args}
    (he : Entry m a) (ha : admitted e m a) (lt : index m a < a.count)
    (s : State) (h : Ready e a 14 s) (ix : get s 9 = addr (offset m a)) (row : get s 0 = addr (slot m a)) :
    Runs e m a s (stateResult m a) (stateLog e m a) := by
  let b := (put s 10 (addr (u64At m (slot m a+8)))).advancePC
  have permit (j : Nat) (hj : j < 8) : Readable a (addr (slot m a+8) + addr j) := by
    have ok := fitAt he lt
    unfold slot
    rw [Nat.add_assoc]
    exact Or.inl (addr_within_sub he.tableFit (by omega : offset m a+8+8 ≤ a.count*a.stride) hj)
  obtain ⟨first,B,v,ixB,_⟩ := readStep ha h 10 0 8 (slot m a+8) (by decide) (by decide) rfl
    (by rw [row,← BitVec.ofNat_add]) permit
  have second : Fragment e b (e.prog.evalInst (.cbz .W64 true (r 10) 8) b) (quiet e 15) :=
    one (s := b) (i := ⟨15,by decide⟩) ha.1 (h.mem.symm ▸ ha.2.loaded) h.running B.pc rfl rfl rfl
      (Event.mk.injEq .. |>.mpr ⟨B.pc,h.sp,rfl,rfl⟩)
  have branch : e.prog.evalInst (.cbz .W64 true (r 10) 8) b =
      if u64At m (slot m a+8) = 0 then b.advancePC else b.setPC (b.pc+8) := by
    change b.readReg64 (r 10) = _ at v
    simp [Program.evalInst,execInstWithSvc,State.readReg,v]
    simp only [show (0#64) = (0 : BitVec 64) from rfl,free]
  rw [branch] at second
  unfold stateResult stateLog
  by_cases empty : u64At m (slot m a+8) = 0
  · simp only [ite_eq_left empty] at second ⊢
    have C : Ready e a 16 b.advancePC :=
      ⟨advancePcAt B.pc,h.running,h.mem,h.sp,h.fp,B.right,B.out,B.saved⟩
    obtain ⟨f,walk,post⟩ := miss he ha _ C
    exact ⟨f,first _ _ (second _ _ walk),post⟩
  · simp only [ite_eq_right empty] at second ⊢
    have C : Ready e a 17 (b.setPC (b.pc+8)) :=
      ⟨pcForward B.pc 8 (by decide),h.running,h.mem,h.sp,h.fp,B.right,B.out,B.saved⟩
    obtain ⟨f,walk,post⟩ := finish he ha _ C _ (below he lt) (ixB.trans ix)
    exact ⟨f,first _ _ (second _ _ walk),post⟩


private theorem checkGen {e : Env} {m : Lantern.Reference.Memory} {a : Args}
    (he : Entry m a) (ha : admitted e m a) (lt : index m a < a.count)
    (s : State) (h : Ready e a 9 s) (ix : get s 9 = addr (offset m a)) (row : get s 0 = addr (slot m a)) :
    Runs e m a s (slotResult m a) (genLog e m a) := by
  let x := addr (u64At m (slot m a))
  let y := addr (generation m a)
  let b := (put s 10 x).advancePC
  let c := (put b 11 (addr (u64At m a.query))).advancePC
  let d := (put c 11 y).advancePC
  let t := (d.setPState (AddWithCarry64 x (~~~y) true).2).advancePC
  have perm (j : Nat) (hj : j < 8) : Readable a (addr (slot m a) + addr j) :=
    Or.inl (addr_within_sub he.tableFit (by have := fitAt he lt; omega : offset m a+8 ≤ a.count*a.stride) hj)
  obtain ⟨first,B,v,ixB,rowB⟩ := readStep ha h 10 0 0 (slot m a) (by decide) (by decide) rfl
    (by rw [row]; exact BitVec.add_zero _) perm
  obtain ⟨second,C,w,ixC,rowC⟩ := readStep ha (s := b) B 11 1 0 a.query (by decide) (by decide) rfl
    (by rw [B.right];exact BitVec.add_zero _) (fun _ hj => Or.inr (addr_within_sub he.queryFit (by decide : 0+8 ≤ 24) hj))
  have D : Ready e a 12 d := C.write 11 y (by decide)
  have shift : e.prog.evalInst (lsr 11 11 32) c = d := by
    change get c 11 = _ at w
    rw [lsrStep _ _ _ _ _ (by decide)]
    change (put c 11 (get c 11 >>> (32 : Nat))).advancePC = _
    rw [w,high]
  have cmp : e.prog.evalInst (regOp .SUBS .xzr (r 10) (r 11)) d = t := by
    rw [cmpStep]
    simp (config := {decide := true}) only [t,d,c,b,getNext,getPutOther,getPutSame]
  have pt : t.pc = pcAt e 13 := advancePcAt (s := d.setPState _) D.pc
  have loaded : e.prog.CodeLoaded s.mem := h.mem.symm ▸ ha.2.loaded
  have third : Fragment e c d (quiet e 11) :=
    one (s := c) (i := ⟨11,by decide⟩) ha.1 loaded h.running C.pc rfl rfl shift
      (Event.mk.injEq .. |>.mpr ⟨C.pc,h.sp,rfl,rfl⟩)
  have fourth : Fragment e d t (quiet e 12) :=
    one (s := d) (i := ⟨12,by decide⟩) ha.1 loaded h.running D.pc rfl rfl cmp
      (Event.mk.injEq .. |>.mpr ⟨D.pc,h.sp,rfl,rfl⟩)
  have fifth : Fragment e t (e.prog.evalInst (.bCond .NE 12) t) (quiet e 13) :=
    one (s := t) (i := ⟨13,by decide⟩) ha.1 loaded h.running pt rfl rfl rfl
      (Event.mk.injEq .. |>.mpr ⟨pt,h.sp,rfl,rfl⟩)
  have branch : e.prog.evalInst (.bCond .NE 12) t =
      if u64At m (slot m a) = generation m a then t.advancePC else t.setPC (t.pc+12) := by
    change (if !ConditionHolds .EQ (AddWithCarry64 x (~~~y) true).2 then t.setPC (t.pc+12) else t.advancePC) = _
    simp only [condEQ,Bool.not_eq_true',decide_eq_false_iff_not,x,y,sameGen,ite_not]
  rw [branch] at fifth
  unfold slotResult genLog
  by_cases same : u64At m (slot m a) = generation m a
  · simp only [ite_eq_left same] at fifth ⊢
    have T : Ready e a 14 t.advancePC :=
      ⟨advancePcAt pt,h.running,h.mem,h.sp,h.fp,D.right,D.out,D.saved⟩
    have indexT : get t.advancePC 9 = addr (offset m a) := by
      simp (config := {decide := true}) only [t,d,c,b,getPS,getNext,getPutOther,ix]
    have rowT : get t.advancePC 0 = addr (slot m a) := by
      simp (config := {decide := true}) only [t,d,c,b,getPS,getNext,getPutOther,row]
    obtain ⟨f,walk,post⟩ := checkState he ha lt _ T indexT rowT
    exact ⟨f,first _ _ (second _ _ (third _ _ (fourth _ _ (fifth _ _ walk)))),post⟩
  · simp only [ite_eq_right same] at fifth ⊢
    have T : Ready e a 16 (t.setPC (t.pc+12)) :=
      ⟨pcForward pt 12 (by decide),h.running,h.mem,h.sp,h.fp,D.right,D.out,D.saved⟩
    obtain ⟨f,walk,post⟩ := miss he ha _ T
    exact ⟨f,first _ _ (second _ _ (third _ _ (fourth _ _ (fifth _ _ walk)))),post⟩

private theorem selectRow {e : Env} {m : Lantern.Reference.Memory} {a : Args}
    (he : Entry m a) (ha : admitted e m a) (lt : index m a < a.count)
    (s : State) (h : Ready e a 6 s) (ix : get s 9 = addr (index m a)) (row : get s 0 = addr a.table) :
    Runs e m a s (slotResult m a) (entryLog e m a) := by
  let b := (put s 10 (addr (u64At m (a.query+16)))).advancePC
  let c := (put b 9 (addr (offset m a))).advancePC
  let d := (put c 0 (addr (slot m a))).advancePC
  obtain ⟨first,B,v,ixB,rowB⟩ := readStep ha h 10 1 16 (a.query+16) (by decide) (by decide) rfl
    (by rw [h.right,← BitVec.ofNat_add]) (fun _ hj => Or.inr (addr_within_sub he.queryFit (by decide : 16+8 ≤ 24) hj))
  have C : Ready e a 8 c := B.write 9 _ (by decide)
  have D : Ready e a 9 d := C.write 0 _ (by decide)
  have prod : e.prog.evalInst product b = c := by
    change get b 9 = _ at ixB
    change get b 10 = _ at v
    rw [productStep,ixB,ix,v,he.strideEq,← BitVec.ofNat_mul]
    rfl
  have add : e.prog.evalInst (regOp .ADD (r 0) (r 0) (r 9)) c = d := by
    have left : get c 0 = addr a.table := by
      simp (config := {decide := true}) only [c,b,getNext,getPutOther,row]
    have right : get c 9 = addr (offset m a) := by simp (config := {decide := true}) only [c,getNext,getPutSame]
    rw [addRegStep,left,right,← BitVec.ofNat_add]
    rfl
  have loaded : e.prog.CodeLoaded s.mem := h.mem.symm ▸ ha.2.loaded
  have second : Fragment e b c (quiet e 7) :=
    one (s := b) (i := ⟨7,by decide⟩) ha.1 loaded h.running B.pc rfl rfl prod
      (Event.mk.injEq .. |>.mpr ⟨B.pc,h.sp,rfl,rfl⟩)
  have third : Fragment e c d (quiet e 8) :=
    one (s := c) (i := ⟨8,by decide⟩) ha.1 loaded h.running C.pc rfl rfl add
      (Event.mk.injEq .. |>.mpr ⟨C.pc,h.sp,rfl,rfl⟩)
  obtain ⟨f,walk,post⟩ := checkGen he ha lt d D
    (by simp (config := {decide := true}) only [d,c,getNext,getPutOther,getPutSame])
    (by simp (config := {decide := true}) only [d,getNext,getPutSame])
  exact ⟨f,first _ _ (second _ _ (third _ _ walk)),post⟩


private theorem checkLimit {e : Env} {m : Lantern.Reference.Memory} {a : Args}
    (he : Entry m a) (ha : admitted e m a) (s : State) (h : Ready e a 3 s)
    (ix : get s 9 = addr (index m a)) (row : get s 0 = addr a.table) :
    Runs e m a s (choose m a)
      (readLog e 3 (a.query+8) :: quiet e 4 :: quiet e 5 ::
        (if index m a < a.count then entryLog e m a else quiet e 16 :: finishLog e a)) := by
  let x := addr (index m a)
  let y := addr (u64At m (a.query+8))
  let b := (put s 10 y).advancePC
  let t := (b.setPState (AddWithCarry64 x (~~~y) true).2).advancePC
  obtain ⟨first,B,_,_,_⟩ := readStep ha h 10 1 8 (a.query+8) (by decide) (by decide) rfl
    (by rw [h.right,← BitVec.ofNat_add]) (fun _ hj => Or.inr (addr_within_sub he.queryFit (by decide : 8+8 ≤ 24) hj))
  have cmp : e.prog.evalInst (regOp .SUBS .xzr (r 9) (r 10)) b = t := by
    rw [cmpStep]
    simp (config := {decide := true}) only [t,b,getNext,getPutOther,getPutSame,ix,x]
  have pt : t.pc = pcAt e 5 := advancePcAt (s := b.setPState _) B.pc
  have loaded : e.prog.CodeLoaded s.mem := h.mem.symm ▸ ha.2.loaded
  have second : Fragment e b t (quiet e 4) :=
    one (s := b) (i := ⟨4,by decide⟩) ha.1 loaded h.running B.pc rfl rfl cmp
      (Event.mk.injEq .. |>.mpr ⟨B.pc,h.sp,rfl,rfl⟩)
  have third : Fragment e t (e.prog.evalInst (.bCond .CS 44) t) (quiet e 5) :=
    one (s := t) (i := ⟨5,by decide⟩) ha.1 loaded h.running pt rfl rfl rfl
      (Event.mk.injEq .. |>.mpr ⟨pt,h.sp,rfl,rfl⟩)
  have branch : e.prog.evalInst (.bCond .CS 44) t =
      if index m a < a.count then t.advancePC else t.setPC (t.pc+44) := by
    change (if (AddWithCarry64 x (~~~y) true).2.c then t.setPC (t.pc+44) else t.advancePC) = _
    have xx : x.toNat = index m a := Nat.mod_eq_of_lt (indexBound m a)
    have yy : y.toNat = a.count := (AppConnectionSlot.word _ _).trans he.countEq
    rw [subC]
    simp only [decide_eq_true_eq,xx,yy,← Nat.not_lt,ite_not]
  rw [branch] at third
  unfold choose
  by_cases lt : index m a < a.count
  · simp only [ite_eq_left lt] at third ⊢
    have T : Ready e a 6 t.advancePC :=
      ⟨advancePcAt pt,h.running,h.mem,h.sp,h.fp,B.right,B.out,B.saved⟩
    obtain ⟨f,walk,post⟩ := selectRow he ha lt _ T
      (by simp (config := {decide := true}) only [t,b,getNext,getPS,getPutOther,ix])
      (by simp (config := {decide := true}) only [t,b,getNext,getPS,getPutOther,row])
    exact ⟨f,first _ _ (second _ _ (third _ _ walk)),post⟩
  · simp only [ite_eq_right lt] at third ⊢
    have T : Ready e a 16 (t.setPC (t.pc+44)) :=
      ⟨pcForward pt 44 (by decide),h.running,h.mem,h.sp,h.fp,B.right,B.out,B.saved⟩
    obtain ⟨f,walk,post⟩ := miss he ha _ T
    exact ⟨f,first _ _ (second _ _ (third _ _ walk)),post⟩

theorem execution (e : Env) (m : Lantern.Reference.Memory) (a : Args)
    (he : Entry m a) (ha : admitted e m a) :
    Runs e m a e.state (ref m a) (footprint e m a) := by
  have pc : e.state.pc = pcAt e 0 := by simpa [pcAt,ha.1.offset] using ha.2.pc
  have h : Ready e a 0 e.state :=
    ⟨pc,ha.2.running,rfl,rfl,rfl,ha.2.argRegs 1 (by simp [argsList]),
      ha.2.argRegs 2 (by simp [argsList]),fun _ _ _ => rfl⟩
  let x := addr (u64At m a.query)
  let b := (put e.state 9 x).advancePC
  let c := (put b 9 (x <<< (32 : Nat))).advancePC
  let d := (put c 9 (addr (index m a))).advancePC
  obtain ⟨first,B,v,_⟩ := initialLoad ha he e.state h
  have C : Ready e a 2 c := B.write 9 _ (by decide)
  have D : Ready e a 3 d := C.write 9 _ (by decide)
  have left : e.prog.evalInst (lsl 9 9 32) b = c := by
    rw [lslStep _ _ _ _ _ (by decide) (by decide)]
    change (put b 9 (get b 9 <<< (32 : Nat))).advancePC = _
    change get b 9 = x at v
    rw [v]
  have right : e.prog.evalInst (lsr 9 9 32) c = d := by
    rw [lsrStep _ _ _ _ _ (by decide)]
    change (put c 9 (get c 9 >>> (32 : Nat))).advancePC = _
    have w : get c 9 = x <<< (32 : Nat) := by simp (config := {decide := true}) only [c,getNext,getPutSame]
    rw [w,AppConnectionSlot.low]
  have second : Fragment e b c (quiet e 1) :=
    one (s := b) (i := ⟨1,by decide⟩) ha.1 ha.2.loaded h.running B.pc rfl rfl left
      (Event.mk.injEq .. |>.mpr ⟨B.pc,h.sp,rfl,rfl⟩)
  have third : Fragment e c d (quiet e 2) :=
    one (s := c) (i := ⟨2,by decide⟩) ha.1 ha.2.loaded h.running C.pc rfl rfl right
      (Event.mk.injEq .. |>.mpr ⟨C.pc,h.sp,rfl,rfl⟩)
  obtain ⟨f,walk,post⟩ := checkLimit he ha d D
    (by simp (config := {decide := true}) only [d,getNext,getPutSame])
    (by simp (config := {decide := true}) only [d,c,b,getNext,getPutOther]; exact ha.2.argRegs 0 (by simp [argsList]))
  rw [ref_eq]
  exact ⟨f,first _ _ (second _ _ (third _ _ walk)),post⟩

private structure Safe (e : Env) (a : Args) (l : List Event) (fuel : Nat) : Prop where
  sp : ∀ ev ∈ l, ev.low = e.state.sp
  silent : calls e l = []
  accesses : ∀ x ∈ l.flatMap Event.accesses,
    x = ⟨true, addr a.out, 8⟩ ∨ (∃ d, d+8 ≤ a.count*a.stride ∧ x = ⟨false,addr (a.table+d),8⟩) ∨
      ∃ d, d+8 ≤ 24 ∧ x = ⟨false,addr (a.query+d),8⟩
  steps : l.length ≤ fuel

private theorem Safe.add {e : Env} {a : Args} {l : List Event} {fuel : Nat}
    (h : Safe e a l fuel) (i : Nat) (xs : List DataAccess)
    (ok : ∀ x ∈ xs, x = ⟨true, addr a.out, 8⟩ ∨ (∃ d, d+8 ≤ a.count*a.stride ∧ x = ⟨false,addr (a.table+d),8⟩) ∨
      ∃ d, d+8 ≤ 24 ∧ x = ⟨false,addr (a.query+d),8⟩) :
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
    (h : Safe e a l fuel) (i d : Nat) (ok : d+8 ≤ 24) :
    Safe e a (readLog e i (a.query+d) :: l) (fuel+1) :=
  h.add i _ (fun _ hx => Or.inr (Or.inr ⟨d,ok,List.mem_singleton.mp hx⟩))

private theorem Safe.row {e : Env} {a : Args} {l : List Event} {fuel : Nat}
    (h : Safe e a l fuel) (i d : Nat) (ok : d+8 ≤ a.count*a.stride) :
    Safe e a (readLog e i (a.table+d) :: l) (fuel+1) :=
  h.add i _ (fun _ hx => Or.inr (Or.inl ⟨d,ok,List.mem_singleton.mp hx⟩))

private theorem safeFinish (e : Env) (a : Args) :
    Safe e a (finishLog e a) 3 := by
  have nil : Safe e a [] 0 := ⟨by simp,rfl,by simp,by simp⟩
  have tail := (nil.skip 19).skip 18
  exact tail.add 17 [⟨true,addr a.out,8⟩] (by simp)


private theorem Safe.weaken {e : Env} {a : Args} {l : List Event} {n k : Nat}
    (h : Safe e a l n) (le : n ≤ k) : Safe e a l k :=
  ⟨h.sp,h.silent,h.accesses,Nat.le_trans h.steps le⟩

private theorem safety (e : Env) (m : Lantern.Reference.Memory) (a : Args) (he : Entry m a) :
    Safe e a (footprint e m a) (stepBound m a) := by
  have missOk := (safeFinish e a).skip 16
  have branch : Safe e a
      (if index m a < a.count then entryLog e m a else quiet e 16 :: finishLog e a) 14 := by
    split
    · next lt =>
      have room := fitAt he lt
      have last := safeFinish e a
      have tail : Safe e a (if u64At m (slot m a+8) = 0 then quiet e 16 :: finishLog e a else finishLog e a) 4 := by
        split
        · exact last.skip 16
        · exact last.weaken (by decide)
      have state : Safe e a (stateLog e m a) 6 := by
        unfold stateLog
        rw [show slot m a + 8 = a.table + (offset m a+8) from Nat.add_assoc ..] at tail ⊢
        exact (tail.skip 15).row 14 _ (by omega)
      have checked : Safe e a
          (if u64At m (slot m a) = generation m a then stateLog e m a else quiet e 16 :: finishLog e a) 6 := by
        split
        · exact state
        · exact missOk.weaken (by decide)
      have gen : Safe e a (genLog e m a) 11 :=
        ((((checked.skip 13).skip 12).skip 11).query 10 0 (by decide)).row 9 (offset m a) (by omega)
      exact ((gen.skip 8).skip 7).query 6 16 (by decide)
    · exact missOk.weaken (by decide)
  exact (((((branch.skip 5).skip 4).query 3 8 (by decide)).skip 2).skip 1).query 0 0 (by decide)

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

theorem equal (kind : Kind) : (spec kind).Equal .arm64 stepBound machine := by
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

  have q : u64At m₁ a.query = u64At m₂ a.query := by
    apply GetMaxPayloadGasLimit.u64At_congr
    intro j hj
    apply hm _ _ (fun h => h)
    rw [show addr (a.query+j) = addr a.query + addr j from BitVec.ofNat_add ..]
    exact Or.inr (addr_within_sub he.queryFit (by decide : 0+8 ≤ 24) hj)
  have idx : index m₁ a = index m₂ a := by rw [index,index,q]
  have gen : generation m₁ a = generation m₂ a := by rw [generation,generation,q]
  have ptr : slot m₁ a = slot m₂ a := by simp only [slot,offset,idx]
  by_cases lt : index m₁ a < a.count
  · have ok := fitAt he lt
    have fields (d : Nat) (hd : d+8 ≤ 16) : u64At m₁ (slot m₁ a+d) = u64At m₂ (slot m₂ a+d) := by
      rw [← ptr]
      apply GetMaxPayloadGasLimit.u64At_congr
      intro j hj
      apply hm _ _ (fun h => h)
      unfold slot
      rw [Nat.add_assoc a.table,show addr (a.table+(offset m₁ a+d)+j) =
        addr (a.table+(offset m₁ a+d)) + addr j from BitVec.ofNat_add ..]
      exact Or.inl (addr_within_sub he.tableFit (by omega : offset m₁ a+d+8 ≤ a.count*a.stride) hj)
    have g : u64At m₁ (slot m₁ a) = u64At m₂ (slot m₂ a) := fields 0 (by decide)
    have st := fields 8 (by decide)
    rw [ptr] at g st
    simp only [footprint,entryLog,genLog,stateLog,readLog,quiet,finishLog,pcAt,hp.1,hp.2.2.2.2.2.1,idx,gen,ptr,g,st]
  · simp only [footprint,entryLog,genLog,stateLog,readLog,quiet,finishLog,pcAt,hp.1,hp.2.2.2.2.2.1,← idx,ite_eq_right lt]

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

abbrev ControlTrace := Lantern.Reference.AppConnectionSlot.ControlTrace .api machine controlExecution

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
  cells := fun p => if sampleBase.toNat ≤ p.toNat ∧ p.toNat < sampleBase.toNat + 80 then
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
  textBytes := 80
  calleeName := fun _ => ""
  mkEvent := event
  stackBytes := 0
  entryOffset := 0
}

private theorem sampleLoaded : (sampleProg).CodeLoaded (sampleMem) := by
  unfold Program.CodeLoaded
  refine ⟨by decide, by decide, ?_⟩
  intro i hi
  change i < 80 at hi
  have hp : (sampleBase + addr i).toNat = 0x37b040 + i := by
    rw [BitVec.toNat_add, BitVec.toNat_ofNat, show sampleBase.toNat = 0x37b040 from rfl,
      Nat.mod_eq_of_lt (by omega : i < 2 ^ 64), Nat.mod_eq_of_lt (by omega)]
  have hi' : (sampleBase + addr i - sampleBase).toNat = i := by
    rw [show sampleBase + addr i - sampleBase = addr i by bv_omega]
    rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]
  have hc : (sampleMem).cells (sampleBase + addr i) = some (some Perm.rx, (sampleProg).code[i]) := by
    simp only [sampleMem, hp, show sampleBase.toNat = 0x37b040 from rfl, hi']
    rw [ite_eq_left (by omega : 0x37b040 ≤ 0x37b040 + i ∧ 0x37b040 + i < 0x37b040 + 80),
      getElem!_pos (sampleProg).code i hi]
  change (sampleMem).read8 (sampleBase + addr i) = _ ∧ (sampleMem).perm (sampleBase + addr i) = some Perm.rx ∧
    (sampleMem).isLazyFree (sampleBase + addr i) = false
  simp [Arm64.Memory.read8, Arm64.Memory.perm, Arm64.Memory.isLazyFree, hc] <;> exact ⟨rfl, rfl⟩

private theorem samplePerm (q : Lantern.Reference.Address) (hq : 0x37b040 + 80 ≤ q.toNat) :
    (sampleMem).canRead q 1 = true ∧ (sampleMem).canWrite q 1 = true := by
  have hc : (sampleMem).cells q = some (some Perm.rw, sampleData q) := by
    change (if 0x37b040 ≤ q.toNat ∧ q.toNat < 0x37b040 + 80 then _ else _) = _
    rw [ite_eq_right (by omega : ¬(0x37b040 ≤ q.toNat ∧ q.toNat < 0x37b040 + 80))]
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
      change 0x37b040 ≤ q.toNat ∧ q.toNat < 0x37b040 + 80 at h
      omega
    · intro q hq
      change 0x3000000 - 0 ≤ q.toNat ∧ q.toNat < 0x3000000 at hq
      omega
    · intro q hq
      change (0x2000038 ≤ q.toNat ∧ q.toNat < 0x2000038 + 0) ∨
        (0x2010000 ≤ q.toNat ∧ q.toNat < 0x2010000 + 24) at hq
      exact ((samplePerm) q (by omega)).1
    · intro q hq
      change 0x2100000 ≤ q.toNat ∧ q.toNat < 0x2100000 + 8 at hq
      exact (samplePerm) q (by omega)



end Lantern.ARM64.AppConnectionSlot
